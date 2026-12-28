import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,true,true),(7,true,true),(48,true,true),(60,true,true),(43,false,false),(12,false,true),(55,true,true),(31,true,true),(3,false,false),(39,false,false),(31,false,true),(37,true,false),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(7,true,true),(48,true,true),(60,true,true),(43,false,false),(12,false,true),(55,true,true),(31,true,true),(3,false,false),(39,false,false),(31,false,true),(37,true,false),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 13087318147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84022336846697872777953286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619751945)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128105521160359))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59926403964941) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 61027123585039))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 134702859460787))) (.fork (leaf 99517816152213) (.fork (leaf 134702859460773) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028197523471) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 135804116164807)))))) (.fork (.fork (.fork (.fork (leaf 135804116164759) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426767385) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833435) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4211023))) (.fork (leaf 4211027) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4473303))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13691347020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))))) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 117659421818926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 14362042454) (leaf 14698594390))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))))) (.fork (.fork (.fork (.fork (leaf 136354475212896) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))) (.fork (leaf 2348867587) (.fork (leaf 2348965891) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 10939949187)) (.fork (leaf 11545476112387) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 21442020302851) (leaf 79187223900077411688054791))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666230281) (leaf 79791760605869319544422404))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 44531361898505)) (.fork (leaf 44531361882121) (.fork (leaf 117110136283269) (leaf 47832447049751)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 6107144219) (leaf 6107160603)) (.fork (leaf 14698373275) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 88255274414894044227608610) (leaf 88255274414894044026257412))) (.fork (leaf 125905692565637) (.fork (leaf 30239724199943) (leaf 56628540137479)))))) (.fork (.fork (.fork (.fork (leaf 128104984289447) (leaf 128104984289445)) (.fork (leaf 33538124898341) (.fork (leaf 59927477723179) (leaf 59926403915789)))) (.fork (.fork (leaf 130304007577765) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 106114751733905) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 34638307680279))) (.fork (leaf 135802505322675) (.fork (leaf 67623924949019) (leaf 8657575985)))) (.fork (.fork (leaf 97926681115943860034904130) (.fork (leaf 118210990497927) (leaf 137826103698209809360273604))) (.fork (leaf 130305886871749) (.fork (leaf 139035177055746581992079500) (leaf 113813078204559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405532717199) (leaf 134704470319253)) (.fork (leaf 118211661586583) (.fork (leaf 66526426882073) (leaf 105181121531399715726983244)))) (.fork (.fork (leaf 105785658228184424664186958) (.fork (leaf 6778806339) (leaf 6913024067))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 66528037642281)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 140203773452495) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 151125025727869210456785076) (leaf 140204310323383))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729341059218685667492022)))))) (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 8255135803) (leaf 16846315755)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 141304224768245) (leaf 4309251))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4260119) (leaf 4276503))) (.fork (leaf 4227357) (.fork (leaf 4260127) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4309291) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4227389) (leaf 4227421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4325755)) (.fork (leaf 4227453) (.fork (leaf 4260223) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4407719))) (.fork (leaf 4555177) (.fork (leaf 4555189) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4538825)) (.fork (leaf 4538837) (.fork (leaf 4522465) (leaf 4407783)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 109961363914776) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 109962840309806) (leaf 109963242962996))) (.fork (leaf 109963377180726) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6a702a74053a1c9c0c9d812702274013a1f1c0f1dc0e38363a0b1d018e0e8ec1a380a3a091d008e0f0ef070e030e868741438043b0e0e060e810741038003b87fb03fb40fda1bec0bed80fb077b41bda05ec19edf04f600f687bb41dd80ddb0d76057680bb439d819db813b023b401da1f6c0f6d81db06db416da036c1d6de0d6c056d04b6805b079b60e6c066d0d36829b009b70e360636811b410d800db0fd607d681eb43758175bf01d60ed6836b40b58135b00d60f5683ab40d58355b82ab00ab4395a0cac04ad822b002b43e5a0f2c072de1b2c0b2d0196874b034b6052c092d0096878b038b703160d16828b40458385b06160216820b400583f9be0fcc07cd0de682f300f361dcc0dcd02e686730273700e60f6683b340d98359b05660166873341998099bc1198019a1f4d07a603a6c3698169a034d0ea606a6e054c094d00a6879303936064c1a4d0526809307137f062602268213400983f1b07c603c686e341718071b8763036340b1a098c018d87a303a340d1a1a8c0a8de028c1c8d0646812302236008c1f0d078681c306c3705860186874341a180a1b04860086878341c180c1be1a0c0a0d0106870303036040c080d000687fd03fd703fa0dfa82fd407e83beb06fa02fa867d413e803ebc3de81dea06f50d7a057ac05e839ea0cf5027a047ae00f41f7507ba81dd06dd60b7403750eba835d015d7e097401750f3a839d019d61a740a75013a871d031d7023a043a801d43f681f6b03da0dda82ed407683b6bc1b680b6a09b500da0f5ac1d680d6a1ab5055a015ae1cb40cb5025a822d002d61f340f35039a86cd02cd7c06683a6a0d35029a049ac02683c6a0e35031a0d1ae0a3402350e1a830d010d6083400350fea83f501f5786f502f5407aa1dd40dd581750675413aa01d41ed5c1da80daa1ad5056a016ac39a819aa04d408d5fe00d41f5507aa81d506d560b5403550eaa83550155704aa00aa879541ca80cab0d2a052a8095438a818abc08a810aa00550fca07cac0f28372a0b9501ca0ecae0d94059504ca806507a560e9406950d4a82a500a57c3928192a0495044a004ac3e281e2a07150d8a058ae03141d15068a81450245601141e15070a818506857828500854382a0c1404158205000543fca0fe407e5c37c817ca03e50ef206f2c0bc833ca09e500f20f72fc1dc80dca1ae505720172c39c819ca04e504720072e1f640f6503b286d902d9603641d6506b28159025978059079941cca06641a6582990099438ca0c640465c10c800ca1fa507d203d2c3748174a03a50ed206d2f816902694034a1ea40ea581a906a94154a02a41ca5c1948094a08a500520f92c1e480e4a1b2505920192f0e920692814941248024b0f120712818943448144b808907094184a04240825800907f141f8a07c41bc5fc1788078a1dc506e202e2c3388138a01c50f620762e06c41ac5056280b1073160cc404c50462803107d1783d101d14368a0b4403458751035140a8a09440145c3c881c8a06450d220522c0488388a0c4502220422f801107e141f0a07841b8582e100e143b0a0d840585c1308030a1e8507420342c3508150a02850e420642f02420442802143e081e0b03820d8282c1406083a0b834101414120a01041e05838101814340a0a040205f870103014080a0804000587fe03fe40ff21bf80bf9c07f03bf20df902fc0cfcc13f003f21ef9077c037cf0d7c057c80be439f019f3027c047c803e43ef01ef381de06de416f203781d79835e015e412f201781e79f073c033c869e414f004f30e3c063c811e410f000f387ee03ee40f721bb80bb980ee076e41b7205b809b9e01b81eb9075c81ae06ae60ab802b90e5c832e012e7045c005c87ce41e700e730d9c059c80ce074e7fc1a700a720939009c0f1cc1c700c721a39051c011ce1c380c39021c820e000e61fd80fd903ec86f602f6780f6077641bb205d819d98276007643db20ed806d9c35b015b202d90e6c066cc09b011b200d90fac07acf81d606d6416b203581d5983560156412b201581e59c1cb00cb21a59052c012cc38b018b20459042c002cf0fcc07cc81e643730173301cc0ecc836640b301333806607a641d3206981a9982a600a6439320c980499f8226002643e320f18071986c602c6406321d180d19c0a30123201190f0c070cc0c3034320a19010c0e0cf060c020c8206400303fd307f403f486fa417d007d3877a037a40bd219e809e9807a07ba41dd206e81ae9f05740174873a419d009d30474007487da41ed00ed386da02da406d21d680d69815a025a402d21e680e69e06681a690534809a071a60c6804690434801a07ea707d403d486ea4175007530ed406d4816a413500353f87aa03aa40d521aa80aa980aa072a4195204a808a9c01503e520f2903940d94c165006521d2906940294f04940094878a41c500c530d140514808a438501853810a020a400521fc80fc981f206f24179203c81dc9f06e402e486724139003930f64076481b243590159380b207324199204c808c9803207d241e9207481b49e0b4803490ea4835201526094801490f248392019270d240524809243890189302240424801243f101f13f03c40dc482e2407103b1306c402c48262403103d1383a201a2435120a880289872203224091208880089e1f080f09038486c202c2603081d09068481420242700840f04838240c103413050401048702418100813e080800090ff883fc01fc61bf00bf101f8877c037c702f80cf8827c403e03de30778037886bc415e005e3c39e019e204f104780078c3ee01ee207710db805b8e03701d7106b8815c025c601701e7107380338ff0d380538809c438e018e302380438801c43f601f6381ec06ec4176203b01db1836c016c4136201b01eb1e0eb006b10d5882ac00ac61cb00cb10258822c002c70f98079881cc43660166301980e98834c40a601263e01301e310718818c068c60a3002310e18830c010c70418001887f441fa00fa30de805e880f443ba01ba3c0ba033a209d100e80f68c1da00da21ad105680168e1cd00cd102688234003461f500f5103a886d402d47e03501d5106a881540254601501e510728819406947052801288714418a008a30428002887e441f200f23c3720172203910ec806c8c0b20132201910f480748e06901a91054880a4072460c9004910448802407c47c1e200e221b1105880188c3a201a22051104880088e1e100e11030886840284602101c110608810402047800407f841fc207e01be182f800f843bc20de005e1c33c013c201e10f700770c0dc035c20ae101700e70fe0ce004e10470803807d860f6007610db082d800d870eb006b08158412c002c30f3007308198434c014c3c04c038c20c6102300430c00c03f420fa103d00dd0e0ba003a10ed083680168609a001a10f5083a801a87c3540154202a10e500650c0940114200a10f900790e07201b21059080c8074860d200521049080480788783880188434420a200221870803084084208200021c3f801f8207c10de005e0c07803b820dc102e00ce0fc138003821ec107600360c3580158202c10e600660e04c008c1006087d003d0607401b4105a080d007507835001504128201401e4183900190434820a400241c38801882044104200020c3f001f0207810dc005c0f80e0076041b0205800981806007a041d0206801a81c150005021c8106400240c110001021f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1773057985c6c1236095305d18344a615309810f9885b442e112f298689824cc12a527298bf88327414d61e6b06b585dcc15e609f30f85828ac1a5608ab0ff58586c1b161ef305898bd2444920cf105788bb242e120ac90f4a8274c19f209229814c3394170608b90ba587d2c2ee608f30f758586c2cd60b4316e4c2c4c6b930b5d064e4972619ca0b8305a1822e43dd63ec98bb985d2a5d9308010b6882604146a0b210f7a4cb267c9209831e64c7c2c1916168b0bb982bcc13e6171b06f582c6c4a912f498bf882ca4125217089da4c7a2c1716177304f987bac2c360c9b12a4c2d0c72930d13058982e8c42931ed304a94f9263e163c710b458d12413e60b5d058d82c4a4493080106d083184130134498f858322c2d1617730579827cc14d6171b06f582c6c193a0b43058982e0c7b130a2304a94b6262fda1fdd150449626100216a10bd08260263131f2905c68598419e20df51344c2a2c2de616aa9544c2f7c1afe161705ff82e3c173e09ff0b1b8b5c42e5d30898f9482e342cc2330906614dc263e520b8d0b308230c66130cf11fd8837aa7a1317ed05498d02418aa167905ac8c82412ba39f1056987ab43e061e0d1504c30f42c6532098bf68310c3d1a1fbd05dc4d0262fda08d51ff88310c3d1a1fbd06dc4ffc6180217ed05498257473e20ad31ab885994196a0b590b2082284157139f186008290c3d1a0bb30650827343ee936f18fcc82ae475e317d905ac4abc617be0d7f0b0b82ffc171e0b9f04ff858dc62e2172e9878c3784130120f18bf687964137a1f989bb8c35d41799277185c6859845f622bb106fa48dc63c563d7185798246a5ae30b8d18b84d5c615261ead06198783252e317190fcc4c5c649c231e115f08b9c61816090b0bb9827cc14d6171b0bf588c4278e30c9d1638c5dcc14d5347195188246a48e31f290b308bec477620af09038c7dc47f630af306454bec63e52166105c683142776333b106454aec6155633b185798582a476317730b0d4f6c62c362db18bb98372a6b6317ed05de836f4111929b18641858ca63631f9b05ed836227d630bed1758c7ab4446136b18fcd82b6a4d630a930f4d85e6c13361f9b0f4387b1c43a236d09258c5fb42d7a0abd05d94c2c6152609db0fed8266c2cb60cfb0f438371c11aa0bed06f687ab467a13531851488f4411aa1ead0f7d82fb42cb60b869718c27d46c630deb057982aaa7463176d0b144a8c615e60dea9918cf9041b11223185b682b4a78630a9305ed85bec1b0e1ec71b68836241bda0a290fb68235414660ad29de8c5f9415a52bd1846a8cf461b660ad291e8c2a4c3eda0a29056982354158e29d184cd833ea63a31f9b06c3487461bda1ead1768c7db415a536d186c387b1c58020bec9568c5fb4108e1f4704ae8b3463e2616bd06494934613360dba9c68c7e6c2cf528d1860085fb417da1e8704c38361c13360b9b0fcd85e1c110e1f47064987c4c2d7a095d06ea87f542c992151840085fc4130217090690834a418a12a518bf88212418920bd29e28c79b4195a2e909a28c20042fe20d6105b087e4260a32ca113f08330a7f233c1106034be4612a6171b0bb985dac2e052b91868182c0c193a0a6b0f3585dcc15e61eeb044d8b284754121918f3582bcc11352e918faa8b0042dda3a9185638aa4613361e869948c5b4c15a5229185b98c7842ee60dfd05fe88602712317ed0f6e85f7419252091867285ce27e23172b0f9585dcc11e61eeb0b3587c6c46232ca11c084f446100234010bf84d44615e60cf29288c31d42de939118400826845a81311190d08224a42230b65066285a125c230801064087f9c70213a11851a85bd254230d870fcd8ee0244231fe906cc4f046173609869608c2e6c14f5341184cd87a6c2c8138119ff082ff477c222a104a94ff862e8608c306fe89f8610e609529df0c2ff45ac12be1840085fc445c2098106888268418a227a10b9485c2263c30b73067987bcc2ee60af304f987bac11360d6b1db048b862fe2086115d089e842e1124e18f458362c171617730579827cc3dd61e6b064d8ed8659420953043988a8411862d6184c1832726ac317f1044f87efc2e1129618bf887ffc163e0dbf0b844b986195a16ec9b30c5db41b11266190d08216274c31e6d06f64a9861bda0bed1130c5db4135a0d889630c32a42d520d889230c276c17b6099b0fcd82d1c108e2fa190d08324a6f4336a10bf849e861a52171106284ae862e5209e1052848e8611b60adb04cd87e6c158e0d8714d0cb0041bd931a18f9182572434317ed067e85df412b936a186298294c2e113aa18bf887824121209529150c21cc12060cc29650c7ecc170608c29250c20042cd60d6b0479827cc2f561ef31aa0826024e43086106f08988446820c9d053585dcc18160d4b0f7587e4414a216950b8a8230c3c723a009310c22ac155617730579829ac2c160deb064e829441a06169506614c0861be20bf10bd88bf06146216409be0c2004193a0a6b0b35835ac2ee608f304f98302c1156176b0f7587d2c3e561ef31860826041a2209a10fc88314413ea16950f0a85c8419863701066c85c0a618308010500821841bea09f50460831d411221f9099a0c32b417d923418430830d41be92d418430826026a8308010fda87d34144209f498a0c23cc13d5214184ac85ce27c83099b04ed4b906193a098106b58e90613e61ef29520c5dcc2c360d129120c30042fda169904de859041b821e589420c792417d9304184cd87e6c3d360adb0b2085ec41be13b81860082b6c2e76358105f8837043f313581860085e6c15b6164105d8837c243031eeb0ba14fa0617ba1f989740c7a943e8a1e949340c30042f360adb06f882fc417622c8186188590269030b3b0f9d8266c18b609db0b6d8362413620df09b80c7ee416712701860085fb42f36173b043d859ec108e1f990f2c826f412ba09dd0f828341418621f79064c85902740308790b6c4a8062c5a0d1f0fdf859fc5803300105494d00613021709067982bcc1b1530018b39825cc15a5) (ReplayFast.packedGroup 6 0x2f5592aa820026eab177305f08be9276ab17ed05f6837b44d8a3d5585be823f412b935558451825724aab0b7319828260252ab0801040c88844193a210504c04d9561a060c9c932ac35ac19393a558535879ac2ee60af30f758226c594236f918284e1561bfa0bfd0fa14c15679ca292506fa827d41986175d11724ee56100217f1056a85b5413aa0a67062b82fbc2cbe16b7062f87ca42cc20af5045582aac2ee60af30f4582eac2c161709062887cc413921f4c944ac7c2c612b2c711e7248256100217f10f948b8542ee60c0b068587c2c11562fb10528837d413ea0d2104608f44419920bd10bb84b8562fe20b730f45829ac2e36170914928af942c16090b15b282bcc13e63015855585fac7fcb0df504fa8230c4fcb175d059e8327257cb08010bf88bec414a209110664826041182174106fa89a242ee13ee584938245c6cc936e58628829444f420d1106f08f44245cb17b5064e4f3963cfa0a7d064e4d39610020a6b06b585dcc13e60c0b0f798314414a20d1118784ed961222170895b2c302c1216177304f985c6c2fd622a492b2c30042fda0869063487e6242cb1f1106284f9963cf217cf1b32cc5c44ccb1e7d053e8327464cb0a6b0f35835ac2ee60af304f98302c1b161ef315f0481966a22089a9fd2c5dcc5f4b0c0b05284de9675721e8a93d2c5fb4152616e304f188e9615a6095d0f6387e6c108d25a5854987a6c2f36099b0fcd82f1c3d8e30f89b52c27a42c8126a58f3687bb2754b1e6d06e64aa962c820de90f8248a96524a0cc29e52c7e6c3d8d2ca585498db4417da1f9b0f438ab44133617231792c2b1c15a53725869b87f4417e23d2516088336a464b1ec705694f496180217ed0434859a41209392586d6888c2524b1fb313f04c49613360e0706464f8962e320ab89712cdbe41685362598fc82b4a4c4b0b3104c04e89615a60dad05f64c896176a09809112c2cec148e2c258f7e85962684b0a9304ed87f6c1336165b067d87a1c1b8e08d506f683194578b096d05694cf163d0e0dc71ee2cfac41bd92dc598e28235447f20c450b9187c4a638b0a9306328281415a616e30f8949b1615260c93044987f4c458b16b305694f3162ee60af30b8d837ac12a60b0306614c31612f609470b2282514153217e293a2c2f6c2c763a3106c44cd16152617d114a282d241b5a08d506f282b4a528b0a930ba4827b43cca22309722c36b415a536458b78826c41b113a45860085fb42c86179b056d85cec2cf616470b2082ba418621e59107887e642de21efd0422827742e0933858549834b4165a0d5f0477836bc2dda17c518e889a02430b17f10b94834a42e113685934087e6c17b60d870f638362458022c858bb6837b2690b08db04cd879ea710b0c011a40837c43f3208db05748d0426e0b23a10f7849c163cda3b058fd88ac1647420df09982c20042e960a6b064e8ef842ffa3ee9045c4a4161bfa0bfd05a14841612d20b989f02c83c412b92e058400833c415e233e918024a816163609f30b45488162d5a0d889e02cb8c419852c058f2c883c415fa095c9c02c32642dd21f989802c87a41301200585f68ea4415a52ff98fbe825726ff30ded06b68362277f336d11c6887c1267f30b6d06f648fe6152609e506f28362415a61fdb0b2d8371a63f3099b0563487e63c96171b04ac8dbe616060952937ccc50416953af9867c82c4a55f31e2104c04cbe618f60a7b04cd82e6c13b60ac7057d8b18461d130f98b1982b4a41f3337904a98339417061e950b9c8fb24145533798bf885c6c1936177304f9828ac17161709047287a5242f31f3119dc4f9e63e161feb057887b4412453a798bf8837ac2fd60af304f98322c12162479857885e2414a12879840088a44130120798bbc825127f731e9b0bcd8266c3f361e870f638a68267730953047187c6c5b7308f3050d4d6e613e617ea92dcc37d46c620cc294dcc2dd43f9931b985c18ef8443220952975cc5d2c14d63be1045c4eae62ee61eea955cc586c1636177304f987a2c2d1638b8925ccdfa413d538b997a482bc2517308010f9482e342cc23c99056a8e964687216a705bb830bc3c5e0d2f04e782a5c4e5225691e348a8e413023de90f10827d457622fb0951cc2004198208c105788eec414a13439840085fc45bb231d905b085d841a120b0904f387f9c68a23c590b058260c7ae23f6896ecc200414020d1117d88dfa4141531d991ac8344c16261ec313ac82bc43e160c8b0bb982bcc14d6171b06f58230c19862ca105fe8ef843da616f70b078254a4eb308010bf88794419822d9891acc20042fe2091b058d82bcc13e6160b0b458294419e20af10460825445b313a59846e85d7464b30b13112ccd1c419853c59840085fc419020b610bb083424161209e71a288c0a41816090b0bb9827cc14d6171b0bf58b8425b333be9040085fc416e61e8b04c085bdc2c1e0a350595823cc141627a1052885e242e113c99840085fc46312277106fa8332416c208ab065582aac2d561773047982bcc2de6082b05f98582c3c560deb05458346c14a208c3066182bc41a261789049985d042fc20ad90f4a83494150a0d390b724e066162628199bf48786a603336d105a687e6c190d2fe98402835126fd308f30595828d277d3177315f4c34ac146933e98458832c411c53de98400821d416420c9d0678829ac63d317730f85487a613a209229f74c24842e712ee9864e8ef84197a17389d74c248c16252ae986c48235453a209da9e74c5fc4170625c905a18332440e20dea9874cb00411a920e9851a833d27ed30d130589822f417461f390ba587d2c2ee608f318d487c6c4291256985b9833cc2ee60af30b0d8c6a4113639489b34c5b0c3fae0b1311248586c44d3177305b94f1a6100217f10f0e881a43ca20a971964823c240d33da9069e8344c2c360b1b0bb9827cc3d16168b1ad44f6a676923cc91ad4cbd2419e125a9856487a5273530981059885c2263531eeb0b0d82d0c5d530d3d06894daa61a2609530b0d8aaa62ee6171a9954c7bac1bd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f990bbc833a42fb21e4504ae836f42d712e838bb98302c18a12683954185fb275070c8305694aa0e2e760847160248a0e3ed22a0c9e41c290c15a52c838fc18b89269070bb305694920e13b61fdb04cd8596c3d0e0dc71781cf7141525370391018b37415261ff71c818362413b61fdb04cd8596c67893903991685db4560931038b3282b4a420731fd1fce4f80e3ed21fd89701c26444e8936038bb98980e3dd6161b06618c80e3da60b129101c7c24152639d51e7a8df72480708e51ad64e00e3d8e280397228db42600708e90b204800e169208d49ffec330c16260d1313fec24cc42913bfd86e585c6c3d0a1fa304a94f7f61696314106614d7f615260b490f328af143dd931fd8549884f4637a1f771eae89ef41be208db066d82b6c13360b9b0fcd8276c3f761e7b0f2382b1c2ef616fb06c3836242ef20be5046a8a9f4181e0d6d0f7682ab415a609650f1987d6412a6171b0bb987bac5f220cc2953ec5d3470fa0cf704a2886341b461e331b544e1f614c62d0d0b0d85dcc1b96171b18da87a124f7b0c0106988ef74445a0d8904ed82f6c13361f9b046d85e6c66b931bd8600892f41a623bdd11168362413b60bdb04cd87e6c11b6179b164082fc2497b0a9306f88236c15b6099b0fcd8276c158e16fb06c487d2417ca08d50fd28319412ee0ad30f198e4b46b9a0cc2909ec5b14198a1f77067b85c6477021ee51a4087e6c17b60cbb0bdd85bec1b1208d504d88dbc42d22388497eec7e6c17b537dd86008cf741be13bdd85d88837257bb083105f84cf7617e217d10fe8859043eee16c5186e4e77618020a93107a859042fa20bf1197a8236c47420dad04cd825b45e493cdd856d82fc259bb2c0106e38596c3fb638ad06c44c3762f62375c906ec33dc2f620cc51baec303c1a620bb11a164ad7618ca0ad299aec590446bb0a3105f84f5762c46241d112e82c4a4abb09b5067a822ac15561773057985c6c1bd6095306c18230a54bb0b1304fc889763c3608f30f654b176180208a10f90836e270bb1f21055c4a17615e60dd30f1587a527f3b0b771f4e8b004158e0dc704cd8596c11b61e870fed82fc43fee083118ce4a6762ee616ca98cec36242eda2e609f4ec2a4c7fda1f4904728c0742ee616cb1a0e89c741b1209db0fed8266c2cb61e8706e382fb41bda2eb10ffb49c762e221ff7059c826b43e960bed197a8db4411e61e8705c385f442c921f9b0f8d8266c2cb6358104a987dec3df61e33040a82352683b336d120ec5b142c461ea50b7c4c0762e9617111b804ffb62fe22b6d187685c2417123c310fcd82b6c1be20bf1069882b4455da09531dd685d2c11961773057985b2c2f9624ec9576c5c6c3e361773047985b2c179624ed9088833dc4d022bac9876c262c171608f304f987d2c19363b6d9dd68254a56db216d19b6c7ddc4ada1fd1197a826b43fed256d9e1887e6c15b6163105f8485b62fe216c50b1187a942df216cb0bb987a2c1b96170905c48f0c43f360adb06f882fc41a6237ad05b285a126f5b0cf705188d602775b0b8310484aeb63eee16c50b5282be27b5b1fa50fb489c026b5b1711069482ce42e961f4b0bb9823cc1be60c0b0f7587c6c10a20cc316508254c595b0b030bf04d2b63d2a26750b9c4e2b618022c01056387b1c13361f9b046d85e6c765b0df11596c2fc43d622fc09196c30041be20bf10f588b2024a5b0a2918164e4b6194a1fa51966825da425b16c50b5282c4c1a261e950b1182ccc12a5322d8698888b61b6209b106078d0b619ee2d0d05318f6c41b09302d8549820a43fca0df1046d82b6c13361f9b05638361c15a60aad0f764d7362fe20b0304a985c6c1936177304f98352c1716170905f0826942db132cd8bf887bac13d61773047987a2c1696170905f08e802419b0aab06fa4fd361a7a0c9c97a6c20042c36091b068d85dcc15e616f31f864f53610021eeb06f585fac2ee60af304f982dcc3d160aab04858ec324c9b09910f464e93616d20df89526c2dcc3de6177304f9822ac3dd60d6b067a8330c2eba0c9c9026c21f42cb13f8d844f8d9d4125d378d8bf682a4c2c860803050185a741b3a16ef0b8c85ae41b76099b11124c6361132095c90c6c5fb4136209450b2285ef42fc53a8d8b0d8246c1a361773057985bcc16e60a6b0b8d837ac2d563911182a4fc3616e61e8b0b0585aac761b09811c888861413ea0d2106284b436198a0a6306894943678621f9b056d837c4185208291706c37b411aa0b870b2d87bea541b20f10f2c880343fb13c0d841482352581b08ab055585dcc15e6171b06f58c142401b1edd04ae4ffd62fda0bf50f5e87fd24feb2c0105638371c1336165b046d87f6c1b1217d105f84e7d617360cda94fac7a6c2f36099b0fcd8236c3d0e0bdb05f88eb5417d932f585f88dac46da13cf5846d82b6c4742099b0fcd82b1c4ba930f585c68fb9241eb0a930bcd8fee43f36096d05ed87b1c6da22e4506c44f5d610020a6116ea4d5d618e60a631cbac344c2c36177306658372c1af21e849b3ac25f462e1267585c182e9412a52a758bf882494173e0c730f4a4b1d619e22a050689491d610021ea10fd08260260eb08db056d87b6c13361f9b0b2d85e1c158e0d8706638ed527b6b08010bf882dcc3d1639b59db282602536b3ce518b84c6d63eca095290dac2fec2ff61ffb04cd87e6c18b6178705638361c118e3b54965ac5cc42eca1684925ac2c0c3db138b58400826047a22375505b94fcd6100217f115d085e24130208b105b84ccd64c6a0c0b05058242c2ee608f304f98bd54169617eb06f08e1543e2a0dd8931ac294417c236e4951ac226c52493235859d85cec3e76099b0fcd8316c158e0d871b688231c55a93fd5849e824625fab0c0b0f0585dcc2de6171b04958a4943d293dd585c4836225bab0ba104c04d7563d16170892eace4946da139d58f4d85e6c13361f9b046d82f6c6da20bf11d6ac79241b112ad59362837b265ab1e9b0bcd8fee413361f9b05a387b1c4d8a36d0986ac362412da2e449faac2f2c2d09) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161b05898344c19f21f710f988cee42e063ce899edc5fb415263e5b046a833ec15f616fb04cd82e6c3f361fbb0f3d85e1c158e17c70b9d85de44eb609530f1982b4c565617731545833dc2e323df30fcc8df0c2cb1275b8bf885c6c3e360c9b0bb9823cc13e6161b05e582e2c1a26170906d18d04a7cb717f10f728efac57360cf69d2dc5fc411f208651ccd87ee410f20b7704bb87da47e861ee512b1833dc5f3717730b0d8344c3f462b9b84a987c6c193608f304f982f2c17163c8a9ccdc30042fe239eb1af582ddc4a3609530b8d87c6c193617730479827cc1456161b05e582e2c1a262f490b848368c3d2a2cb506b2833dc11aa3f430b8c833ec3ed20ae91b154946e2fe20a930f198efac11aa0cfb057d8266c17361e9b0f3d82b1c2f8e0ad306d68acac2ee61e8b15458bd242e120cf7057285c64678638aa9df5cedac3dca1773067b8586c3f460d129af5cc3b45e9220f89cf5c5c54182a292b0f198cdac76d617730b0d8344c2f460c0f0ffb826b415263f6b159582b4c158e099b0f4389daa7ed717c705cd8261c4ed71e6d04f64edae4ac62a2305bb4cdae2fe217ed05498235419f60afb0f7d8266c1736165b0f4d822ec1b761e7b0bc382b1c2f8e0b870569836b4565617730f4585e2c77fa2a230b84833dc16ee17191c558786c123608f3057987f2c1bd617a50fac82d64157216b90f0882a0c16860e030b19827b42d460c6d04ae82f241b7a0d3105a24e2ae18020d1306d185e8c168a0c0f06388590415d23f429595c7bac2c360b1306898308c12661633070182d0a525709530b8d85dcc3fd6161b1d744d8ae13361e9b045d836ec3cf6164105ac8e1741689342b8b698f5743eee0865116582c5413a60da50589825dc2c3617731545833dc3ed225cb0f728a2e24b9708d5067d82bec2df6099b05cd87e6c117617870f5d85cec7e863a229165c5fc42fda0a93053c8d62c19ee2b8b142585dcc3d162f490b848892c3d2a0d6504728235416ee0cfb0b8c8266c11760dbb0bc382b1c15a63f430fb485ba416b2095d042185ae24497162b0f15823cc15e60b4b048d8812a50970d4b0b0d8812e496a0b1304bb8308c3ed209310f824ae2e15260c7b197c8266c1bca2f249ac5caa2c2ee60d4b0b0d892d416260977061187da42d5a09311dfc4aa2e2fe21e8b06e58f22e596a17089645ca9cc3f7208790b0a82c5416ee09771db98ec2c7aba23c30fbb4ec2e2fda220b0bb985c6c77fa256304a9833dc3c6617191df987e6c2e76084711e187e642cb23df3067489f0a441716cb0b0d8344c1b4625f30f1987e8c19ee17190f728efcc3f3623c31ef94efce152616fb0f6388fce620608d49ef9c21ec1af617790f22497ce2fe20953131987c6c193608f304f988f0c17960b8b0fbb82be43da209710b8485a143e920cf706c485c643dca09db18218266c19f608d49db9c2f143f8a0cf70fbb8f57477fa17730b658586c15f20d130fd18254c4c661f1b04b8823cc7ea92a739719884cc47661715060a8aecc2ee634b304a98326c178a1fc504f9833dc3eee0b8b14d94aece2e3622b304a948ece616609531a5985dcc59661f6514594a6ce2fe20c150b528eff42e1217730b9887c2c2c363af90fb848ace696617731659ceff4516534b38b0d8344c3f4628b385e2833da616717f10b8d87c6c193617730479827cc2d960bcb05c582f143f8a0cf70fbb8b2d415f21ed10b84484ce7aba1fc50fbb4b8ce517216391169498ce12a6171b0f8d8326c2ee608f304f987c2c2c360bcb05c582c4c1a262f4910294bf4e43a62f4916c985dcc2e36095315c987a543c56092b057985bcc12360beb1cd14874e3d160b8b0bb9827cc3dd6161b064d8bca4118522d3942985a4c7aba1f7712a98cd8c3fee3163065287e9412ee1ed906a582d2c2ee608f3067585c6c13d60d8d16414954e160609770ffb87e9462c52153861187b4c19863bc306f5825dc15e61fa50fb48322c3e0a0ad105784914e1ba609d3192c4a14e77260ca51ab14814e2fe23e79067885c24596a21789dc9caa4c6ac52b93859987ccc1a26347104614b64e2fe21f0b051587bac2c360cf10f4a8230c1a260ac90542824cc64852a9385498265478621f9b043d835ec7fc62f491d0985dcc2e3609530f198a44c3eee0c65056982b1c1b8e099b0b2d87a1c3fb6366106f64a44e2fe226e3055682fb43d0e099b04ed8a38a74271f0b05158586c3d2a0b130b308e04a68272cb51311833da702717f11f3c833c4159217089ff1c7a2c1716177304f98586c19360d1304a98368c3f4617a3067b8303c2e321e4505a285de410e2342506c449b8e2fe20a930f4585c6c12a61e3305698371c2cb61fdb1471c36243e9217090f6882be43d9608f30b158786c425933639e1887e6c10f636631ab1cc58c3fed256386b287b9477fa0cf698b1cc2c41b120be51a988b8326cc70ca504ca8598470c61fa50632825dc77861ff717118b08a70c71f770bbc8f57463463bc30ffb832b417da1e8704cd8276c1b121f4917218d734659a39a38689824cc118531a38549825dc2cca1f29119185dcc2e3609530f1982b4c158e16c706e38266c1736165b0f4387f6c1bda0d8906b6830a4181e30c51c3e833da46470a2b0f7587a5411860cc30f998be4252472f4906b887a2c533a0af89711c266c6c471e8719a04988e2e321e449d11c5d6444452a238ba585c6c76d92223914185fb27847171b04a94b08e152609db05638362415a61f490f198d7327f87171b17e1ceae4118537c385ee89f0e2d7a095c9de1c330c4df21ed899e1c8dc43d2923c38bf682a4c3f4a1f691fa182f942fca1ee506c48276c17b61fdb04cd87e6c2cb60b3b063d821ec108e0dc7107887de415a6095d0b51834127e8717ed046a8cbe419f616fb04cd87e6c3f7617870b9d87e6441e21e590b8c825743ef209dd06824b90e2fe2161b155c85dcc3da235d49921c254c2e361f1b0bb9823cc14560c2b0b7287a52608717ed04ed8376c17b6099b05cd87e6c16760bbb04bd821ec108e) (ReplayFast.packedGroup 6 0xd3d1cbd4e4be10023a5904608327414a2160b048582bcc13e60aab0bf5827d4167a08c29617c20042fe21f290b308ce3c7a9a0cc304618ed3c459e177305b9820ac14d6171b170a826043fe23acf0bae8f7a4193a09f50b4182aac12a616e5142e4eb3e100227710f108c622459f08010bf88302c3e1608ab15278314414a20af104fa87b241a4217891e884ed3e6a9e0df504fa85d74167a3be910274d53e11560aab0b5585dcc15e616f305b98b8542c160a8b1f9a82942549f17f106f98302c3e160a2b052882bc43d2a0ad90bc485f82409f080105b9829ac13020c9d045885d746311338f951c837d411560aab0bb982bcc5c2a160b15d04c63e2e6e09c5145c4fa3e5e9a3d4d05898330c11861ed305ae8d81a451f09c50662822da591f161b048d85dcc15e60a6b0b8d837ac7e1f2ab704614bc3e2fda3fb71807859742ffe0b2f06398843c1b120be51c3b826c41b62280f04f74843e180209db05ed8266c3f3608db0bcd837c417e20a311ac08590413de17b11407c91dc3d7d300f9ffb82a3c732d3ff79dfb8d99c3f360d8716424efde18020a9306c48a7d413b60ddb05ed87f6c13360b9b0fcd8596c11b61e8705dd8371c1be20bf105f6837b414620aad0b208d9dc11421f211bbb82b4c2fca09b3162e4ddde2fda0a9304018280c3d713377848c82e1246ef0c010bf682a4c2c822c5d045087c8410060ab905ac859947905367786008aa242eee0c731ac0859043d9e17b10417891de751a2d0c9c3bc37c415b61f9b1701481de2eda1eec9fdbc5ab4106236c69bdbc7e6c4f6f0d8705f64eede2fda0a9305e187f0c12993db78bf68257417d220f092dbcb004736f0ac714dbc266c11b62bdc90dbca2dc1ae60d550bc785f7c2ffe2cdc955bc360c3d060953115083272596f0a19064e4d2de2cb208e9045085902516f17ed05498b55c199e094f06bb825dc159e174f0f278353c119e0c9706538293c14f216251e0b8f0c43f36179b056d8351c1be20bf116eb837b43d0e098704cd82e6c13b6177b06c48943413620db11196825941aa608330f898324c2d7a081296ebc2a4c18520d8904ed87f6c1336165b05bd833ec3d0e0dc705f689b1410fa2d710fc78fd5c1b661ee5056987f4c3e261ecd1bb34fd5e152608d50519825945b8a0a051a128dd9a46af3667142b836225aaf0c010bf68ce5c17aa17d506ef85f7c2c4a3c171e1887e6c15b60df105f88a15c1b120c290fe4837b470af31250f434a15e13b61fdb04cd8596c3d0e0dc705f6837b4458e0a9299cbc30945b2d23978656822d43c992d979e0b8865c1b1e39979e188a65e3f36173b12b24865e5e2e17ff1e1887e6c1526366706c48276c3fb6099b0b2d833ec3d0e0dc705f6837b4682e0aad15e84bc5e180232171e1887e6c2f360adb06a3837c417e236670518836242c82358104ed85ec413361e8705f6837b4189a3766990bc5fb454ce0a929e0bc2d1c44ce32309a0bc26542cca2d6714fa8362413b60ddb05ed87f6c13360b9b0fcd8596c11b60b3b0f4382d1c1776094706e3837c417e20bed06f68300415260a310626859046b0208a10f9085ec46ece17ff0569829e413660db910268aa226ecf17ed05498324c3e2616bd0be18f59e2d66081296b3c5fb4152622671b3387e6c78620bc30be187c4c2ffd3667860085e6c15b63b2c9533c2f0c2f861f129133c7d1c198e1f9b0b2d8361c3db60ded0614837c240cf21a10f2c4fe9e180217ed054987e7410ba0c5d0ffe8280c1b3a0b5306ff87d3c2c4a0d731ee38dc9c13361e9b04ed836242eda0ded04c38361c17361f9b0f5d82b6c1be20bf10f58859042d820dc1041c4dc9e1802095b046d85aec3d0e0b4706f882fc417da0ded06148a7d41b120ddb05ed82e6c3f3609471c13820e41b8216411ac0831342f6208130f894e09e180216c1065685842404f16bb0f5d8266c173609db066d82bec1b123c0d06f84f71e14ca3ec7061c87aec17360cdb04c38871e50820bf09f63c29241a9236c785f882fb463a20ada9563c2f04141932c78fcd87d1a458f0aad062682b4c2d661f129263c5dd418860a8c9463c220c12b930c78516820b41b6d3f4795a38340c160636071fe18254a568f080106398330c3dd609eb06f585dcc11e60af305b98792c14d6084b05a582aac12362a8705898344c19ba38471a23c2b542daa0cf49c23c2004193a1f3d04318f0142e7e0b5705b38f5d41a8232a90b1185da27b0f171b044d85dcc15e608ab06798892413e921879b038230a7d0f16c30f6182ffc12260c73112c4aa1e100217f105ec87b641ac20d589a43c2e6c1b352487854985f94156616b30b5c837b455220dba9b83c2a4c3dca16e311f94ac1e2cfa0c7d064e48c1e4ef609169e83c266c167625649a83cb0045e05250784008aae419e22e4304e8898927c0f0b6d052185a326c0f240704a985c6c1136177305798586c3cd63f4d06894901e2d060933064e8c7ec1a2520078ba585c6c12a60b830672822e277f70bed06f682ab4446123fb8bf68590c12ba1efd0bc38266c148d29fb8b628344a63f723b10535487ee2d6217f10464896a26df7168b1e64827cc1a7a0b1b068948bee3f4a1f691fa14b3ee3e160c8b0b4585dcc15e609f30535837ac1636267b068949dee100217f10f28825443ee1237b84cb837143d2d2d7b86f682fb41ada30d49cbdc29ac2e36247a98bdc788c54b9217b8fe287a5a7cf70db505364b9ee1bda367b95488276a4cf7093305d18d7241685327b854982b1c104e3482963dc83d41ada3fb8923dcf6241939387b92c4833c250f71f650fd18a90477f93fbb840085fc413520ba90bd487ea4164e0b1705fb87c3c143a091d164582e2455760bc50fe2833dc3eee2a8b1eae8be6a5577342b0bf88e96c3eee16ad053c8d8ec67b60ca50f328a4ec12a626330b8d8326c5246177304f98302c14560b8b0f4a85c243d922fb0949dc2a4c3c662004909dc2b1c13362e3b8f4382fb26c7717f105bb8c3b4544635eb17a485c242ee629b3055287c2c2ed6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f30b8d87eac16d60a9b3bb082374115a6d6105e9878cc12a577618bf6858c4dac20bf10f198236c2db6397b04cd8316c2dba17870f9d879a47c096d61a63082a4a9ac30e0306818325c3f4a1f691ed6965863f360cbb04dd85bec3fb208d50f7285d62fcc37ba115bf878cc2d26255f1d2c9e1841a260b130fd182d743c46099712dc9f1843d2d42618556858caf8c30a930b308245c98c31631134087e6c3d8e305f05695e1862c36091b068d8b23c2ee60af30b7985cac17560deb0b558230c19ea1733049991e86119a0c74bdd0c7fb46abe16d3396082a4c19860deb05798246c1a260b130f9e8318c10c616231e028265c16ae1e970b308245c3f6226810fcd87b1c15a6096d158253a8615265c21059285c943e4a1fa706fb8207c193e0a9f06cf85e7c11aa0c73067d85bec13361f9b0f3d85e1c2e765721245087fb4ba4148a195bf85a4c4abe5f2117ef8e4445ffd5f2190ef82d7416262c8f228055c862fda09c5066285b14d4420ab70f37832bc12ba3a45054c82ec42c895d218bf6878f412ba6a2112b48d57c4c0617730f45938843da60b13068d85bcc2d5621851c888b5bc7d1d4e218661837ac15e6091b068987cf472223c04b510c2714198a16c5055b879bc195e38051d2257086100217f137808358416c217610fb085c9c2cce09e706f38205c1c02170106048585c18e64f410ff69270419861eeb04f5837ac2ee608f3057982d2c16560aab048d96704142a0d15066285b145d720dd906d39c504134d59c1868987cf441d149c1a0e0888fc627e3eaf0fc8507063cc24ac1064a828541a2a0cc50b62821441b4e09a706059630414154ac19aaf9cb063da60b130f0d8246c1a3608f3057985bcc16560deb0b558230c167a20e8ac60c5dcc11e62eb9042582d2c2d4e17690f7285b6445f60ca6a7a0df904c2820c9d0535859ac2ee608f30fc58352c3dd60a4b0fa58230cd6020a15068a833143d8a16c506d383464134e1769059c85b64e28316a71df78329ac28321df15b28d142fc83444115b28330c3dd60deb0bb982bcc2e5609ab053582aac12360c9d21208325410a142419d2c8adfc1a260cf5049985e8c1a66170d063a511063cc2166137c08327414d61773060587bac10a208c3064a9ac02df03175d0fae8240c16ba54813940821443c2a1715064a8adfc162630290b0d8786c12360d1b0bb9823cc15e616f30b858312c2e560dab05d582c2c3d961e2b06f585aac123208c3067a824cc2e660c750bc683744119a0df91aba887eae5030c0b0b0585dcc15e6172b0b8d82aac1236229f067a55206591e255d0b0982c4c192a0cc504288d67c18160d83069985dcc1356170cb780cc6fc19be17df063989bfcc002660122808cf7ad60326031b0352c0610020b730fb9833cc3de62a4d0bb9823cc15e609f30b108586cdc0145019c888268410c21f73067987bcc549a2f4d047982bcc13e66e018f958226c1ad6229f064e598065ffe223f10ef8327414d6166b0f3585dcc11e60af30605834ac11561eeb0ff58586c15d60d8b06fa8230c75be16930fc188b84146960018ff68f7fc47fe2fff95b28330c4b721eeb0bb987a2c717d23ff911f88cfa7bff33df1c888d7fe16e60cf31cef85dcc15e60d3d0b418586c11362a9e937fcb23c69fe1e8306da89d7c118628ff04fa4d3fe52fe3f7f15268e44251ff273f0f7585dcc667d3f7f84da89dfc73be391093bfc360c66fe391095bfcc97c62bd337f85b9833cc5fbe177305798c0fc72ff089b04a94a5fe6f7e0d83133f826d464fe207f17ef499fe780a09f510ef8817a64ff080105da826d41a1a0981103f8ad944b72307f846087e4240ff2f9f111f8331462bd37bf840089d7c73be08c306fa827d43dd60bb50bb98260414d60c35064e4c6fe563e0dfd05fe8bafe2e861eeb06f585fac2ee60af304f982dcc3d160aab04858a2fa717f3f3f04004a2fe1002391106fa8fcfe430a3d4d0460829424e7f0801067a82d04513d333f8f5582032467f313f13af8230c13ea09eb06f587cf451bd313f859e834f42d0609f504a985aac3da616f3068d8584a447f171b044d85dcc15e608ab0f75879ac7fc9303f8b498980c198a2f9e97efc2dcc19e627df8bb982bcc3dd625de99efce44410c20cf31ea682bcc4bbf2a3506614e77e16e62cdf06794c77e2c6232f490efc240c2eba0b5d06fa8a67c4ebd3adf84a98d81c126616c504918584a59bf1773057987bac11362d5e946fc23cc15e6081b048d8584c53f6329e93afc22ac15561773057985c6c1bd62d5f94928230a6abf32a910c34957e193a360717e1829aa62bf0953130185dcc14d6397b064e82c4c68e222a0992fc5c6c11361773057987bac2c361e6b16e48330a60bf0aad197a4817e193a2c7104554be7e6b3e0c9d0b35879ac11e60af3050d8226c11c62a9e9acfc240c16ba33b90b094a67e115616ab0bb985bcc2e360d1b04a9824cc2c252a9f90a48584a653f1ed3049148a7e3fda090305ae831d412a617a30b094a27e100208c30f7585dcc16e609ab04c08308416192b1f96b88bc3c55de36af064a8b07c62de08611c888f53419e61ef306618230c15e609f3068182c0c11360d6b16374b07e57de09c5046282b142f1e0dff0bff8aa24159e0def05378efbe3dca22fa95f7c79dc2e6e1677063b834dc166e228f0b6287b9445f61f3690f7c37d44fca09f49777c34ac11560df50bae828d255df17f1063982a542d2a29250f3b85c6c11360c9b1ec3859842ee60af304f98ce3c18161f0b067982e2c48f2215096b7c20041bea3daf04608fe9414d5316f9fd78f534198608c3068182c0c48de08ab0bb9829ac2e362c6f864e85a0c12a5246f86fa827d4146a0b3d1e38834aa7f5f0de105288302c2c1617730579829ac15563daf8400837d413ea234104608327414a20b3d1f57c242c6b7208c29b57cb0bc3cee3aaf9f4782184695e17730f4588614615d34af845587bac4c06234110c34c2be14d6392f06fa82aac2d560af30b79837ac1a3608c3068982c4c1266) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b045585dac3dd6094b2d1889284198609af2b388356412b208d913905fb263c7a0d6339d89e424ba12173f0fcd82fc41be20bdb29045ab26f41244890442917c412a616d320645f32643421658ae64c2a4c2df60d870f638235467a21eeca264c20041a7a1f3d13af833d4168209f4a864c266c2f0e21a0a064d9d2413b60bdb04cd87e6c168e5749b5c49cec2ce9308010bf887ffca8920d6105b085b9c1c026249064e829ac2ee60c0b0fc585b2c3dd6345104288330c3cc21715064a8380c16061ed305b48329cb7120ad106fc8269c7b5a1fa50fb487f443f3620270fec88f0c19761758b124c78f41ac679092e8482d9c98930bf12904837c2a893478916b892124f0930d3d0f9e89d7cc6114849864e9cbc414d6166b0bb9823cc11561eeb057598c24118609b50fc151e26b5124b892dc4dca2417e16b898bbe8224a97130c012ec4837c411b6099b0f4d8bf02bb137489064e9cbc414d6174d0bb987bac11860a832744820a41852327b04cd87a1c168e1eed062687c4a9d130c0106c4859c42fa2175b1a4385902b513728905f89b2241be17289846d87b6c1336165b0bc38331c62216c898f589322610620d88ba44c34f43e7a275f3e8451226180241090f1e834f43e7a73b1046189d7c3f360bdb3c849742417e20df12d848590417620da73e8456c263c8217d106c4826c41b4e3d4cb184c7ffc2dce7d099c88827d2ba1317ed046d87b6c1336165b0bc38331c876179098bf687a6c14b6099b0b2d82d1c188e43b0a084c327414d6166b0bb9823cc3dd60a1b0461824cc2ec57a098f798e77c13e60d3d132a5c82613626af0a904c30042f627af0a104dabc42c817c09854982a0c12660bb33a04cca4412a55409b97887d8c1a7a2fc3060d5602614d61e6b0bb982bcc14561eeb06c58330c11860a8335f853fc62e36089b0bb982bcc3dd61e6b1fa68230ad7e317f105498254c430a16d306e982b4c3d2a0d650bb282ecc2e121f6d1eea517c612c61e633978567c63e8e73b105be8224ae3e30c01056387b1c1b8e099b0fcd8596c11b6179b0fed82fc41be27af18b20836c4d5e317d106c452bc648ea0d98b978c3274f9e20a6b04998bf0af9e30c9d05b18b6e42cd54cf1840087e8c18c60a63064e96f8414d6166b0f35835ac3ece0d930bb9823cc15e609f306a5822ac2ed61eeb0ff58586c15d6094b0f798330c11860b1322b882604134237c104fa82ed43f0555718588834443f0545719be083564ace20922b4b8c590492e31e9b0bcd8266c3f3608db05ed979c617e20df10418836c41b11567184009a9c41bea094106a0949c2d4e30801046082b04a4e31703055285b6284e308010430827d41bea0d0d183f5d1c6100217f10fff8794412a20d5105a88582412121717046b85b5c1bae0837048087c0410120a092ad859ec6144a1636a3d8c33142d8a66e0add8c218c2f462b7ea5d8c7e6c786173b18bf68211c3e8e43b184ae8224c13ba1f12b6d8c266c2f0d4db185ab9d6c63cda4030aad8d8c442c6e0d733c988327414d6166b0f3585dcc11e60af306f98302c3e1616cb0695822ac3dd61f2b0bd5831ac1436089b06618230c144a4dd134588368c1266176304a98374c3da65a310f4b87d143df168b18fff91cc4192a673104a982c0c2fc20a35067a821441a1a166d23d059cc6c6620956a398c255cc662095306e987b4c3df267e10f4b58cc62e6608cd3fe85f4c62fda173b042387d1ceba221a104ae914c613c60892bc98c78f4144a69d1066187bac13d60deb0bb9823cc15e60dcb05958322c15564dd12118883a2f463098504cb568c6194616310f8982fc4198e165b0f6d508c63d6a0cbd0f9e85ed416ae1e6d2c188265c88631785050a83612b0630de30fd887f341be2503185438266c11b54031973d9bf42ffa30b5712419bf463cda2b050bd8836c473ba0d88a3e8c7b942e323b810fcd832ec2f7616fb055c8235416b20a651a408dbc29ba379d1048b5d7462fda206710d0828f4192579d18b3087ca42ee169d1b52893d444ebe08c30f75837ac2ee60af305d5821ac2e36169b06458254cbea20b5734688245cd9a242d10f9e9734285a308b33e08973462cc209f4b668c28543c2a2306ba68c7da419461f990f8987cec18b608c6b468c7ffc4e0a09970fb28798c1166090d053657d462f6a1663066653d462fda0a8304c185a0c167a173d069e82a5c12a61f1b111f823cc179617ab066682d5c3cda565106c28265c3dca0de32d2887ec41be208db0f6d8266c2cb61787193d8331c12ba0d230f8955946142a178504cb8ec14b4a31661048b5a9462d2616d306e982c0c3da60957064b93644192a0a15302882a0c13060a9722488245c118a0ac504cb8efbc3d2d605193af8230c3dd609eb0bf585dcc11e609f30bf985d2c14d621f905f982cac121617e1051a833d41b6a2ee90548821429b23729113af8230c3dd609eb0bb9823cc1b961ecb059587be43d2e0a350651832b419ea0cbd0f9e85ed41b0a0b5704cb8378c3e2632c71b685ca4615061e8304c182a5c892209170b30891c45dde0a910bb985fca89230c0105498a2dc3e1209ad1cea8db4465ea0bed0fcd85f443d0e0adb0b208266c1be21e9106dd8381c158e2c5d06508cf443d196311a6f091f8490224ac1064a85b148c22161b0f0d8246c591e1773047982bcc2fe6171b05f98582c1bd608c304c185a0c152209531656821428c2354110f699b04412a616830461827ac11e6081b04915f0463ffe17b51f3d5b0462e3617730ff58248aa8231613069e87cf44ebe08c3125c833d290230c9d053585dcc3dd608c33580827142d8a09170f4b8255ccfc30cad18ef51f862e8a4be12df0cadfc2d26255ea5f0cd57c48a61ed305898786c11e61ecb0f7c885ea9bc30cc30f75827ac1bd61773047982bcc14d60b2b05558246c193a7ae10ba28344c1626355f06318588c46f566e184cb89a043d2d7ae1bdd082714198a091704cb828d419ea17b5138282d5ab9c31fff0ff6835749ac20cc30f75827ac2ee6) (ReplayFast.packedGroup 6 0x84b05a582a6c123608db066d8266c17361e9b0fdd879ec3d760a7b05a2825142ef208f91f0187d3c1b4a0b0333828285414261ec50b8c83264125e1641065c8790413021769064882f6454a21708b382c300416260c230b1887c1419320ae90b2054c16193a5be1053585b142ee61faf0f7589a04198608c30fcd824cc1376095305818f80c3e9d51058fff960e43f2a16553d9c950142c5a090f06df8a8041ae60ac70f638371c1afe099b0fcd8596cca5208db0fed87dbc980b0bf12e5c837c2a80b0a930fff9efe4165a172d068782efc1ae60b7f3294823bccff208630f9f87ec41be250310be659fe6b7c216c519c25efe6180217ed0fff917e418d216690b87835cc5802178f0b63994a417360af704bd879128bf3597906b9859cc58020ac70b6387b1c1b8e099b05cd87e6c2cb608db04bd8251c2f36087b0fed82fc41be20ad12904972e4b6f209bf06f78585c8be20d6304a98327414d61e6b0bb982bcc2d960a2b0f758362c19861ed306e995de414de4f79919687f441b1157798fa287be4190a7b7990c287a52b6f3652939bc8218c2edd7379864e96f8414d616c50bb987bac198608c304998254c16067f3913409bce2b2f31fff2cdc82bfcca520cef3c3c83274b7c20a6b0b6285dcc175e1eeb13408330c11861f9b0701824cc197609bb04a982c0c169e0a3f0fb4828e43fb20c110bac8d20452e17879860085fb415261fff0f1e8218c174608bf04a987ec42da60df1046d8336c13360b9b0f4d87eec3cf60a870bc382b1c14f6094505a28257415a61779065987f34154209a30b188aa92b3730a930fff8304c3ce60a73056982b1c3d8e0dc704cd87e6c2cb608db059d85e6c108e1fdb05f8837c4a41208bf365c8358c19de5cb9b9048d602d9731fff064e9042414d645f10bb98254c3dd60cc3058182d3c1802206710d08d2dafe730c4f1ed687cbade730c010bbc8f7cc431a0c9913fa85902f67317ed054987ffc2cba0bc3041185d4c2cfe0cff06b985ffcca5209ef249c8218c3d7e1fb106f88d21412894939864e96f8414d616c50bb9831bc3dd6268106618230c3f360e03049982f6c1376095305818333c1a7e1f692c6c828e418f60a7b06088266c17360d890f4d8336c465958398bf682a4c3ffe48d90b2e87f0c2ea6167f067f98764193a0a6b0bb987bac198608c30701824cc12a60b030667834fccbb217ff190b87d1c782e1f9b04d689edacbb365292df0827bc2d8a0c6f134087da43f4a5960b0ecd2b64642e17ff32948218c13de1ebf0fd8837c411b6099b0543879b42f994ad9860082d1c198e099b0b2d87a6c13b61edb05f8837c4a4121ebf06b19a1a413dd58d98fb487e941a0948d9854987ffccab2162d069682cb41a1e0bbf0f768361c3f360adb0fa3837c4eab208ef0fd889a043e7e0daf26ac82dfc82121e3d39d8535662d8a5bb0baacd94a4ae920b7eb2acc30042fda76990634859a4121e0b8123cc82bdcca5245f104a985b4cf4b20df10b6d8316c3e762564bd2cc2a4ce0b20c9d3978829ac2e9a17730f758230c15062565059d8266c16b60ac70413859c415a60829061482ecae0b30d630507836c44aca0b3b0f9d8266c18b609db0b6d8af741b114799854982214dd321fb105079c6648212166304a985b4ccb321e4506f282b4c7a0e0ac6b2ccc79ec1af6099b0fcd8236cb2520bf0b8ccd6ec42d8a08f712b28d20410ca3724b74cc37c4690a0d44bb4cc7ffcf0527c1906df82bfcf41265290677922643ffe09b10fd8822fc10c65bb10b6282ebc4d021f9b05ed85bec3d8e7b1906c4522661be208db056d8266c3f3609db0fdd879ec158e16fb328c83624f0927b19854987ffc193a5be1053585b142ee60baf0f7582194118608d5049983794e8116519854987ffc13ca0945046a85de418ca1fa5056982d3c3c66095305818330c3dd609eb06f585dcc11e60af3053582cac15560c9d0f9e9132441d17c198bf89e4a4193a0a6b0b35825ac1ad61773047985bcc13e60c0b0b65822ac3dd617ab05758286c15961ef306618230c150609332cf4917a4ca5208e33cf49d0a43c5a092d0fb3892843c8235810fcd8361c6682083ea2f4c35fce85179e98fb793a82b3d30a932cb4837c411b60cdb056d8266c17361f9b04ed87eec3cf60ac70413829ec2df65d69208495da491d209532df085b4c160616c50569913a43ef21f2f3a948313a89d350e906f2836243eda7c08a474c7dbc786250e985499dda415a60de504a28235410ca1778bbb4c36b46da15769adb487dbc8c5209e5264456da6152609532df085b4c160616c50569998a4e0d15d69b29496ca41afe16172c0487d1414de1fd11e18565a61a6243a93d34994a41afe09530b6982cfc4906083106c4820a41852327b1548837b2f4d3410905bc96ea412a65be10b6982c0c2d8a5fa93c348276c17b6099b0fcd82cec108e68a8bc34c3004e0d2686984d882ec4841170698f978313c3fa21fa5128683622bf53179b0fcd82f6cb2521f2f05b787f444d620d88add4c30043ede09b105d8984a473aa1640a1d4c2fc411b60cdb056d85b6c13360b9b0fcd8316c3d3609db0fdd85e1c158e0827041d829ec2df60d870f9d96ca482120b7904719a2a43ece0801060085fc43c5a092d0fb787d3413620bb106c4859043c8209812ab8858843f221ee119a25a2a6180217ed04a996f8416066a290b628257441e21f7d0b2c82a6411421f2f1b528313ab65308850fbc994a41afe161704a99602416061f450567829bcea531fa50fb482412ca530cc52678514a63dd21640bc94d50a4e8515929854982f6c2df61ec7371482b4ac2530c0106e085f4463622682b714c26c41bca0d890b2482352cc530de52314c251411aa17f90bbc5a8a618020afd0f2c859643cd21ee90b74890742c820c990f975d0a611ea4ea0aa14c35fc10c675b10b9f5e0a62fe20c133564878b4125a1f6706c987e4ca7921e3d069e87cf4fd925d090461950241be21eeb069885dcc17561f4ca9e4c3274e5e20a6b0f3585dcc15e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b905f187a4412ba16410f7482ad43f8177b58fff87e34e56a177f047f85b9c2dae0b0f058f82d7c1b7e08bf05a782ebc10f20b8d0bf687ffcdd6a082d057f825343e46095d06718224c137a0abd0b5c8c5c42c5d6eb58fff95ad4812a0afeab5ac5b147e8e2b7f114887fb49c420b0336d25cad616da1eeca95ac20042fe2095104eb858dc100217f105a887c043d2e16c53f305e2d6d4aa7b552f9a982d4106216ad197a582d63ffe0aff0416822fabe6b6b552a1a95cd4e66a08d4ab9ac5becc9aa1f9b0be88f372b66b1fe10ba45acd612a631b91fe15ccd61526413506a985f94e9aa17d105f882b6c3f367aa50fff85dfc11fe16e70b6b82c3c163e0b5f06df9a8d2826b68350be882fc419b616db05cd8316c107608870be387cece4696a358b1787ee45ae17235860085fb415260ad3341a87eb42e9242d50f608f812a86b0ac738f88266c2f625835846d837c2d06b0a9323aa837c411b60cdb056d85b6c13360b9b0fcd8316c3f760ac7041d878ec14f608870be38361c3e760ad32aea921543ffe08ff05af9175415fd55d58fff921542efd45d58fff9a75490aa0b0eb4eac7ffca3aa4855058f547563ffe48550b7385b5c1b7e08310fd690b5414f20b8d316a97e947b6e36752e6a858bc3dca1f78b16ac7ffc147d42d596c482a8c16995cd58f5182c12d9ab16c30f618784ae9ab0a930f5996352c9ab0c01067d8c1042df558d5860082a4c8eaa0df1046d82b6c13361f9b0f4d82a1c2df61641046a836cc53714755ae2a83002f6ab4a553d2a93552d6ab178704238311c13361f9b0b2d8236c17b60a5b262453556dcaa58553caa90554f8aa6c54bcaac5fb4a2aa5f95069193e543e255155b34a9742457b9415586638596c3db62bdcb72ade89411aa083105f88236cdb626c94bd2ac7924a9295a55847987fcad4ab6995238a529562fa25494b92ac5fb4102a1eb90bde8c442f8ab0b232c2a571562f626970b62acb3442fd94c558f4d8296c1336165b059d82d1cb329585585498e6dc15a5485586d689a92e0ab0c01042d87cec2c8216990b2c57e5612ba29b70bc353e56cd2a38910b1989694178e17c70fe38266c17361f9b04ed8791c19b64c053b4a82fc2db2b173b042390652eb2b0cfb0b7d8266c3f36178730ca56656188e4094b4cac20c4a92949958bf88582c1b165aa4b0cac5cec832b1f47204a5fa5619e639df05798360c72fd769586f89482410256695860082d1c198e099b0b2d87a6c3c8e1edb0b20837c42f620bb104095b2563db657150b2d8331aa92b0bf1324ac236c2db61edb04cd8316c2cb617870f9d8331c812b17ed10d09d744112616590bde82572ae2b0a930f598c4428e2b0801060085fb43ffe083105f88236c19b60adb0b6d8266c17361f9b062d87a6c117617870563820ec3d760a7b0be385bec3e7608d506b294f94112a0d152eb2833142d8a4da50bbf823fc2dce16d7058782c7c16be0dbf067782ebc3dca17590b178888c169e0b8d1d2a9af943cd216e90574825742c821e3d04108327450f20d030661827ac5ffe08f304a082d2c17b16be58fcc87e14120973e5ae708265aa7cb08010fff9d79417521fa905878dc0c171d75e58fff975949b4a177f047f85b9c2dae0b1f05af836fc14f20b8d0bf882a4c9aca4765056985b4cdb4a21d30ff685c2456fe1fad0400830043ffe1749159587b842ee60b730f25828fc18221fe105a785904430a0d0304108330c56ca098104f5821441ad208f30b8882d2c1ab209d8a3b2c7ffc3c660de50bf28adfc19de162f06318786472e97d659ff28330abacb1fff26d282bfa9acb1fff0bbf823fc2dae0b1f05af836fc14f20a930fff9e1942c36091b0bb982bcc14d60deb06618230cf8ca1fed06818adfc147e0b4f0f198304415a6086d0ba45f19615261fff36d28ef842da63bd10b17591962c461e2336d25e19616260d130f1198a9290cb161b048d85dcc15e61e8b0f159ede2bf4b0c110bd685d229f4b1649053282fc416b208db04cd822eab74b66a524d2823549b4a2bdca9d2c2bf45ff163a585498361c3d8e2ed10f765b6966abe5be0a6d2c2a4c11b60adb11d08266c3f360db305638a00a934b16fb0f7d87e6c2cb60adb05c38871abd4b3c311e0b87e6c15b6235705f859a962c920b49197a5ea962d5a5cc8ad52c5c24430a1f1104285ca96180208a10b3858a962fda0a930fff8368c184a4ff1288287e7418ba1ffd05018234c1bce1fbf0fbf9e824f38a16ef3294917c41bfe095306b99e8948c4a5a310fd7904943f360bdb06c3974941b121e3f0656881daba4b17f105c4829943e9e0b03066187bac17d617730b7987a2c125617090bb291712824b0adb05f8859246cce0d8904ed8266c6c461e3ea312dd09411a97a258600833ec2df6099b0fcd87a6c13b60adb05f8837c414626c890b205d0961aca53c5064e829ac3cd617730579828ac3dd60d8b066182c0c3e9e4fc522e287eba9f8b67c50fcd826ec7c0567c5856d87d1c17e21f130fe883814404e1fd8a9e2c34f411861eeb05f585dcc2de61e8b049591714b4621faea2e2c86145d0179c584429f51418260d732084834f43e7a08bd046187bac2ee61e8b0ba5836ac17564cc50fcd82f6c2df66f8504ca97d14e18a0d310fd8826c4a98a0abea662c2b6c46ba3580aa62c2f6c1b0e0d8905a487bb418da178d0fa65c3161be208db04cd87eec3cf62078afa2c9a0410ca1f9b05ed8362413620df1046d87b6c1336165b0f3d8331c128a1ff90f895f5161bfe4b853e2282654bc8a0c9d2df0829ac2d8a17730fd787bac3f4a0cc3046187d3c126636f8af22c218c157e1fb106f88236c15b6099b0fcd8276c3f761e7b06c3825142ef208651bfc5f116a60a0d3d045e8218c11860abf0f7587ec42ee60df10f4585d2c11b60adb04cd87e6c13b616fb37c2c23541aca09e50f7283624125e0b89065c85c446ac14b858400830042fe21f950b2a94c141a7a08bd043182e8c11860abf04a987bac13d60deb0fd885dcc11e60af306f887a2c2e96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165b06e382b4c16460aad0b26569762c86173b0b238b092e4bb0b4706638266c2cb61e9b04ed87b6c98914c5d843d859ec3ef20d04b22ec3664596e080106cc88414c059485d854982f6c3fb61f9b0b2d8ab441b8e7774b7cecb28475724e9cbbcec265c12de3170b3ced3de417e1479d960082b1c3d8e0dc704cd87e6c2cb608db0fed9f6768b3a0bf0aecec276c17b64d9d84cd87e6c16760b472cce516766cce4c88bccec5cecb33b0847204a5a67659423ab910035c676152626811b4287f443f3632f50f638b9129d3b080105d485ea45445669db24a9aa741be17a9d8f9482dc2b53b1ee50b225aa76136231b13e985ca7614f2429ca94ec7b9485ea52f4a14ec5fb4e23a0917305696c742eaa0d7316009d1c42c6e0ac70f6383574138a099b0fcd82cec108e095d1078879a462f61e970fb48325c1a063088ad8ed55b4e8e2551d064e829ac2ee61eeb0661879e412f20a9715c88325aaa3b1e79054b8260c11860deb05798322cf3a1711da90e85ecc2eaa0d7316009d1c42c6e1ec72a1a87fb43f360b5723d88adfcb7623a593c308344aa43b556d220e858dcc83a47b10fcd8361c3d8e2f0304ab59076cbda6eeca20ed5fb4ceda29253a38879e412f20a97064b8e954193a3be1046187bac2ee67decabf6d6fb4e8e229251df485c6ab7db1e7904bc82a5c192e3a55064e8efa4fbdb0dcb05d5821ac8462090d2296936c2cbdb0c732df09b694e8e216931301879e42ee60a970b8d8260c49723fe0b776da3b42c6e0c732df09b694e8e216931301879e42ee60a970b8d8260c7fc20deb05798246c16260d1332328318c3d2e0997345689a02d1db676d14929d1c43cf20979054b8325c74aa0c9d1df089d7cbada08c2b3b6c5c6c3e36089b0bb9823cc15e608ab05e5879ac19ea4231064e575b63dd60cf50bb98372c8461556d8ff683574171a17ed219687e6c15b6173b042387d1c12ba526d063982454152a29250b1b87c6c4342089304798368c13c60bcb3d18549b6975a6ead2dd6879e412f20a97064b8fc44f3a20d03048b8330c3dd60deb0bb982bcc3d5609ab05558246c101a4dad06898e96484825bb1067a8224418e95bada04a9f9842c6d4badb6d68245c138a08c50b1b8265c43424530b6d6d1ec49b5b732d0b1b5d6b6180217ed0bcd85cec2ff6084704ae8ffd43efa17f504ba87ef42c8217c1052c5bab63e16088b064585a2c2ee608f30579827cc2e361ecb06f582c6c198622a10fae82d747542095704fc82c4c3c661e970b1b832b4594968ad8fcd90cb2915b0917205697cb4c15b0a952d16502b62ee20c95047857cb63e160c8b054585dcc15e616f30535837ac2d567d64b596d60b415254b2d84ba85902e65b0bf1041888d5ac65b53cd064950cb615260bdb06c387b1c6da20ded055685ab49059452d8fff833343e9a0d330b36524b660ea21b5291682fc41be21f9b05ed8361c6da20ded0f24830a41b11462d84ae85cd42c815a2d8b4a8a4942e3631e91183548b6108e1f472be6508b61526178704238266c3f361e8705ed87b1c6da20ded2c16c26b43d5a482d976883622e05b53cd0bfa540b616060dd8b016c30641301402d8b298794c13ce09d714828de945e9157cd8bf694f34b3e20c930bfa87fd4177a0c3d04ae54f367aaa17ecb1e6c5fb4152609e30b719b73612ba0d2305695d7363e52387aaae6c30042fda0a99064c967368a52095cb4e6c5fb415d216e9382a82572c39b71f505c69fb36d69a764d06009dd34b89a0d8904ed8376c17b617db0fed8266c17361f9b062d8596c11b60b3b067d85d6c1776179b055d8371c17e20df1046a828c46b021641395287c84de9a237715445bd363f7236f10b975dd364a5a0d8904ed8266c3d0e3341059f5ad3618e6764d2f269f5342dee4e4d0b0f5f5361002414d06d482ea42f521fa9059382c5c3e1e168f050e8303c105a3703044a8840a829b664d3a265f936105a0c5eaf26c583c2e7e4e4d84169d132ec9b49712d4693132cc9b5c4d06c48276c17b6099b0fcd8236c3d0e179b26268cd04d8995c4da5d88d99ad89b082d0fef5313660420c00ba26d9034f91a478cb226c200415aa16d505f78597c3ebe0cf513af822ac155616ab0bb982bcc2de6171b06f58346c7ff9478d84009463415aa16d505f78597c3ebe0cf5045582aac2d561773057985bcc2e360deb068d82c4c1a260a7913af89ff41985518da0c697a34183d418dbd46820fcbd1b0cad2b46836245c4609daab46cd99c3f360d87103b5ea364ada6a8cad46d2ec415b56a8d853c94a32951b0aef1686832faa51b08013a1482404a5697c8d844a834542d8a0cc5350682004ea1a0ad50b6a8597c3ebe0aaf04b7833d469022681045582aac4ebe1f9b0bb982bcc15060bdb0b7d85c6c1bd60d8906618279411aa4df50fd282f3c3c9e2ca11b7c5d436100217f128868242413ae0901040494ad4e7ca7470a886dd0a4f3d209af134087e6c17b616fb06c48279411aa0c6531d2832b4107d6a0d8457859bc4d021f9b05ed85bec1b1209e5046a83194c74a0cad060f590363e3a16c30f618214c18a60a530ff387f5c3c3a0b933ffac584c2c36091b068d85dcc15e616f305b99efd63d160ceb0b05837ac2d560a7915f08bd34118642710fc15b7d6130a1eeea6fac5c643f323b810fcd832ec2f7616fb0b5c8ebc411a971f59e1887e6c2f360adb0bfd82fc41be20c0105188d99c2c820d8906508276c17ea099b04268b8eaa5eb09b10f728aba285eb09b10b8c8c10c1b116cf585c495dd418e65ba537ba593d62fda1edd041e87962b1eb0bf1066d82b6c17361f9b041d8361c6bfa1748afbace44442c96f758fff9a65415fd77758b9182b4aaeeb0a933c5a83294132a164905a48219414ca1e6504a493e9417e208db066d82b6c2db61edb04cd82e6c3f360c5b0b2d87a6c1b760b070bc382b1c3cb6088706c387cec198e0ad30f1987ffcef6a35fd0bbf823fc2dce16d7058782c7c16be0dbf05a7821e4171a0c010bf687ffc11da31710b178290c64f6) (ReplayFast.packedGroup 6 0x177317ef87baca9455ea38fcd9ba8e1b0e1ec71a835da8e3d8e2c0133c159a8ea9460cc2a351c7a6c2f36099b0fcd87a1c17b62a60a951c89841bd962a387038241c13360b9b0f4385b1c5e0574a3a7919e28aa9474f231b7c5928e3d720b9505dc5e28e18162b650bb982c0c784570a386dd82eec13360b9b0f438376c2d8e503ca791c230c198616831b2a59c8e11360c9b0579827cc19e60b8b3a915cc8e14a27523062858c8e3cd60d6b0579827cc1b161ef33a91c20042fe20be106f08e6d2f24708010bf8879ac1ad60af304f98362c3de67e238b848ae8413016e2385288314417c20de11eda5988e180217ed056d834ec2e7608470fa39e674e7620df104ae8324c3cf20a3d052c82284148a1e98a211d608c12fa0b8eac11cf39412fa0bdea411c5fb415261f23059188e92804717fb29165ff0e15260c93044982c8c458977c38bf682a4ceb860c93044987c8c1646095d13d285e1c3f0e099b05cd87a1c128e3d670f765d70e2fda0b470ba38266c17360b070bc38221c3f1a095d0f919070e3e6a164cbf61c32b44276473cb761c32b46f6e1f46bb61c2a4c3ce60a73056951b0e3f361ec7160090cb2d5871e0d31618201c63f22c00b161c2fb47f221e0cbe61c200415e20cf134fe878845d061e8ab261cabe416e144c38bf88254c2e360c9b0bb9827cc18161eeb05c5829441986170905f08be42ee8717c5260255d0e8e867d42b3a1c2094cf3947438bf6832b42c6a0bf51ffa829d412ba1f8d04ee85932fa870c010bf687fd42fea1e35049a9950e965a095ca2a1c7a2c6c0621d2aca1c2a443c720d39049c8d2b2a28716f5045585dcc2e362925332182f7cec87422d10d09a90acc8709c505168f262f4871e710f949a90e845a67830fcd87d1c11260c933fc19d10c185a72dd062f5d10e2fe20af5055585aac15e616f30b0582a2c14a20af10bc49cb7477297f838bf682314158a096f05578278c6aa9678385ed8361c3d8e603d1b685ae0ef50608911741826aaa7070bdf04be9c0f4bf797d8384e2825f4c8996d838bf887a2c1316177304798302c3e161ff306289520c19e171838fcd85feca1796183861c8380c3e857e838fb487e94e5056e8386c38cfe4ed077e5d1e1855a0e3d52492cb341c7a1c9ffa0d86bd41c22442f060b0cb541c2f6cbbf94a83903b83622e50717190f728235419f616fb04cd87e6c2f0e173b13305520e19920a90b241cb6c43e15448393198bf4c81060d1306d1824cc168a0d311b845020e2fe21e1b155c823cc3f121fcb0bd255c0e3eee17791eae898cc50f60cf70b8c8f7cc2c8a0da306988b1d2fa0717ed0fb4883c43cb21f9904ae85c6413ba4c5cbc81c5fb43ed220f10fcc825742e3209a3262e5040e44d21eeabf01c7a6c2f36099b0fcd87a1c17b677dcb301c200416e60a6b2b7e5680e58c26a0384ed82f6c3fb6099b0fcd8596c168e08473601c371c8e794c03845582aac2d561773057985bcc14d60deb068d832745d5208c2b001d7ef44d027ffd9e528b002bffb0a790b30922b29ffb099b0fcd8276ccffb0adb3ece51ff61802515d0bf656ff63e321640b5fec266c3f361e9b056d93132c7fb173b0b2387bf410b15dfd86c39df72dbfb1e6d05e6537f615260b250b9282352cbfb1f9b36ca517f619e269fd0578567f62e325a9cb4fec20042fe21ed104e88e6a2c3fb084710d09cb72fdfb0ae304b683732ddfb08010bf8832c4615156fd864e821d4130146fd869082602f5fb1e9b0bcd8296c13361f9b0b2d82d1c3d8e0c47239e573f69efa21850f458362c2ee60af3045587bac3cd67d64b47ec5a54524a171b044d85dcc15e60c0b06798e44418a14f7dbd9e83142eefb477d2bbedfa5412062fdea3bec8924eaf97b7d845582aac4ebe17730579829ac2e360deb155b5f5f610020af106fa8330457d1757d8400837d413ea0c3519125e5f61802179b0643859043c620b4ca8bedb3d4c399617d86da8b90282fb0db5064e5f9f62fda09db05ed8266c3f360b3b04238868440ce165906748c63294fb08010bf887ffc19020a8104b08358416c2176106848589c2e4e1fa70b338239c2dce0de7040b838042e020a792bde5fef643427ddcafdedb3d4d6996fbd84b685f9415c60bb2abdedd4f4e77a1695149285c6c2ee60c0b04285cef6cb7a08f52ede83094f57a0926aededeaf4124e479d367a97af4fd9965bd8f3c825e42d4e0ca72c1e8801cd33a1773359a87bac1a060cc2af5ec3004dd7b4c552ece99254d9ea0df1159683622f57b2fb10b308302c1416160b04858ad94f67a1773047982bcc13e60c2d0b95829ac2e360b2b055585fac11862ab7379e542f64d0617ed3ad682bf42c7a1ff4b79ed5cf43fda175d128855cf6193a0b3d1d0851cf6434241dcbd9ec302c2c16090b15b285dcc15e609f305358c052fa7b0a5b0b2d8311c434232d4ba9ec78a43d521f5504aa82d5458c2092705ed821443f360c0b0b058242c56ca17730579827cc14d60ceb0b8d8246c2fd6292511888230c556e7c3d36ca8585af87b09c52a1e832741a7a1683201e550f63fda0b5d0fc1824cc3c25583d86d2940b416063dfcb81edb3d4e3e9503d85f6980f6d65a0deca01ec254c3da61e12afeec32b43cda0aeca7eed08b4dbb977dd86f682db42eda7e5d06c45ef763cda0ded0f438361c13361f9b056387d1cfbbb08932f6e8324adbbb3341219687a1c3f36099b0fa382b1c83b959dd856d87d1c1be2089306988368c119941dd844995b7419255edd8bf682a4c15c61ee336e655b762fda0a930f9182c8c12ba0ce3056952b76164629b0b96ec5fb4108e1f4704498324c3dc631a0b66ec2d1c118e099b062d85e1c3e76675cbc6ec2a4ceb2a08d50f3282b4c158e4d9d0f635037615260cfb0f7d8266c2cb60ac705c38e892cebb21a135ae8819cb6bb55cd0b2c5ad76168e50c9060085fb415260b4704638266c18b61f7b0bc382b1c3e760ad30b2c879643cca08d5040a945763e3208992ce6505762e620cf0bf2ece00c15255e5d8549836243fb6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf330055342e1002780b05b987dcc2ee608f30605822ac2ed61eeb0b0d87cac2f560c6b0528831441bea09f50489823041a420bff049f9082c1a1a1f110ba18e2d42e05420b8bf887ffc18ea76a3211687e6c434259dd04e4859b2f0174af305ff917cc15e609cb05559802e1bea09f5041a824fc100247f304c087ed4eb6216bea3f9c200419820ac104fc821bc1946163106569a80cf5fa0b4d04438e7d4ce8575f3840082944c4a60c50a2f9c20041016160b06c5823ac2dd60deb05288314457c275230b8185d0caae21f8304c097dd4bf257af38400829448b460c50a579c31cc1226161b048d8346c2ee60af30b799efd299e7170306615d3cef66617453bb985b0c18a60a530feb829dc144a1fc505ff821bc18e60b132ab19f18c2c357773853c82e34fae60dfd05fe8275c10ee1743303987ca43dd6226923595f5cef2e60b97065b87ca4cae60a252b99595ce14567c6334595e5ced8e6617305db945cc18e67b12a8b9d314cf62561738f949a9cc2cc24e732499971ca9ce749930bb982dcc14d6171b235988c44585d6a738639989cc4b1220652139589ceb8e647b2a139c31cc524a5c738512835fad8e708010bf88794412a20909048b982b43e526bd333d8521ce12021f0105049ca72c0e70dfd05fe821dc14f24ae312c453ece158a7cc336c1917f2cf6738bf12dc51ece524a2aa924c956ece158a62d2b5d9c2dcc3de6177304f9822ac3dd60d6b3eb2576ce3de639df2bbe9af8aeb6721850f458362c171617730579827cc3dd61e6b064d8fc3ac3670a930f728dc1ca0a63bf306dc82994136666b38b14836228d670deb0bf582bcc13e60c8b048593ccaa5677da3046158ace2fe20deb1d3c82bcc2e120c8b20ae5d2ce168e08c704cd8316c2f0e1f3b36095a2ce14561e2b049585dcc15e616f305b98322c3c164f3386789c0cc15e157338bf88349454e9473384cd87c1af6676493371997f4c3eae095f0bdf829fc176e0a790f94954ccca654d33842387d1cc6595533a949820faca670d7f0639827142cc20b8d2499d990c54723a5915f49300c2ee6660304fa5b8ce2fe20925069282e5c2fde0cb7053c87ca4ffa60b9f0639827143d2a0a2b0f15824ac2ee60af30b7982dcc19161e0b12c49d73415e20b8d3819c200414a20c510ba08abe2ffa75293060f57f4e100217f139e98794412a209d70feb8245cb7a70b8d2ffe5af4e138a47930fb85cf4efea60895064a82a54dda60a77043b87adcb8a60b8d187a85cdc3cf231beace9dc60cd3a716fb06c38db441bda0a933b418f0c41b662002b769c2714158a16613d698277cb2a60bfebd69dab4c19be62d2b569dcb4c13fe62d2b969d8b4c872617aeb169c20042fe20b8d2e7e8b5c4f67a5f2d104a829443fe22ba10bc490f8cf3a21e2104c082a44b4aa1f72bfa9d254c2d861ec304298277c183a1e93053b829e43e52166105c69264c2ee6795305ff8fa1c12261e1b048d823cc15e61f6b0b059a54af2a75293049f5654e8726086eb4a9db88c2e054953bd29837f417fa0877053c87ca42cc20b8d0ba1837ac7a9a0af3151c88332f4a748530f5b829e484a60c733229879dac4a708c1237e5094e98a61e772e29d4a4c136d6c53ae718204a98a70c1305c68b5c46d5d6453b54187e6cdb2a1e7916b885cda90a71661053c9d64aa0a71ee505a28235453a21e7aafc9c5fc42e1209e115d085e441b1a0a90a3c9c7c2c2d1636fb0bb9827cc16360b13167d8e5ea8727432d065187e6cdb2708470fa38be82eb271f2916b882e348b2749930bb985c6c524a2c2ea4c9c20042fe20c0b0f858294418a20af1067885e242e821e2106648f4428d27099106c45ea4e3dd617eb0bb9827cc12166e22a949d08b4ed461f9b33b15f24e1b1a089117388314299271e790be75d24e3cf21fceaa49c2e34585d64938b8b827dc121e0c8f04c7829e481261e7916b885dda812725650b9d9668c101d6f13852185ae29e271e7927f15dc4e13620df11a42859128e270c253d89c28943ced5b138ffa85fd4c62617c10b1e9950ac6270c0136898316415421640b689c5fb4b2261ff50bfa831642e6a79138fde82572b22753a50bf65a44e180217ed381694f342cea1e75231687fd2bc2754133a098d9ecfb397613864998f3411256613b67a9404cc3997a1386789920c13096a138621826f41b7172138bcd85cec108e6c12a109c36c42c517c138676858a2b82776c3046a5b04e2cb247fd0f2c5d04e77f60a92aa09c2b1c1b8e099b0b2d87a1c3fb60ded3b3182fb2a0271e712f5e5804e2f36173b04239f324ab9a2066a7f1c7b947c4977e38b1287bc2afc71ef12f5182b6a8fc71ead064185832b7c708a10f4c5af8e13e61e83132a5cf8e642e17fea9f1c27d4eafa417ca1f1c2004131a7b7d26719ddf4c2fa09f4aaf1c30042fda0bd50fea8ea92b3c723fb0f2c5a78e18e6402d148287bac13d60deb0bb9823cc15e60b73060d8206c1916091b11248344c5c0a0b12a571d040c2e8572e38b1c8a2e2a5c717193171c7b943c8942e3845d836ec9cc55ce385b68290c3d194ce384c69edf4bac554e38b7e82894112544e38f368e15c74c158e385f687a1c130e0d8704cd82e6c3f361e9b058385e1c110e17fb2ba155d8e3cda2e90b3b1c7d1cfd85476385f68920ca5455b638bcd85cec108e206710d091ff42cb143638f85822acfaf95d6384c682ed413e94d6396bd82a4aeac76efd06785558e3e3a089d0ff387f5cd9aa0a770b0d82c6c5c86177304f9824a416e6168b12835398e16b20ab8bb31c5ab46cc156638fed8920c2cb60dc716005698e15260bdb06c38b1841a5a0b2d05765098e3d221640be31c5dcc16e62588b631c7aa4184a0df0ba31c37dc1a1e0a8f06c78203c1a6e17773b51830943cf22996b031c7a2c13160d8b05c585dcc11e60af304f985dac3dd6161b0575879ac193608c306619528c556e6da2bed1c29ac2e362ab6b6d1d50f42e060c9d0f69834f43c2545a38fa082484130159a38fcd9da8ad3476e23339198c8cea46) (ReplayFast.packedGroup 6 0x62a31b6887a1c130e1f9b04cd82e6c108e0dbb060385834141a1fdd04ae8310c151a1fbd32515a2ee15265c3b0f1285c943e4a08a50bcb87bdc1bee1fef040f8347c193e0a9f04cf8367c3c3e58e3060082fb43d0e098706c38266c17361f9b0f4d836ec3cf60b070bc38221c15b6173b0fc699e6c2c820c010bf68c5c41b9e1e91391d85894af360df10f918228412ba0c4332515c8ee2f3e082d396585d14cf965720ae1dc30042fda0a933aed87e7410ba0c5d04fe8200c18060a0306eb8223c113e08df0fdf87bfc62e2092f19a091a8c3d0e098704cd82e6c1b760e0705838221c3f1a679b0b2087a44c9460aa105465d76e100256db04d482ea43f520bf70f478303c184a585b05c7820b4171e0c731b8185b1463be1f76ab6ddd36c19aa17f70b6f87b7c18be5cdb0ba28589417be0c73041699132b9b736d1197a87e6ccc5574dba8ad9546cd1b670db04c78277ce0b568db86478337ce0b570dbb5ad83094aeb6705b0b8b8243c141e735b041685e3aaeb70a5704af8297ce6b6082d0bef5ad6e13ee17ef382d5cd6e62e2435b3a319c16a86b70c010bf682a4c17aa17d50f2e87a742f9e62a32a098a344164642caa4add76cc722257aaa8adc5fb415260ac30be18208c106e1e9f0b3f85bfc3d7e4a5b0bff85894d4b76ec3190b5296e18e6082d18b8891dce5960b2f04f785d142d8a0c6f0b1894b8c776e47330f3d5616e6da21f9b056d9fe6ae0b70c2512418db443f3667fcbfcdc5894bc255f9b8bf882c2413ce1fe7253e55e6e83862ad0b3cdc28c4472d479b846a8f42414ca66b2b5cdc88143dd94b9b85ed8361c3d8e4d62b1cdd25c49899439b8fa38331c782e1f9b0b2d8361c3db621c6b2cdc83c4b3c5459b85db828b41afd599b86c5886148be5499b8516830b4137d519b8549826542fca31632fd282b4c182229b1064182934c585469bb7898ad72f5370a4337de56a6e3e064260b54dc20042e7a0cbd0b0c8e77c4ebe16f5056082602d9376a833f0187e6c2ff6084734895126e144a0bc506f75626e3dd61e6b064d99a8ae13746c3060085fb42f3617fb04239644c2fea1ff5069a82cd4ca85471b92c49652af63770ab2ed989624f7554b1badae87962e637173b042389a0cb2265b5cbe8dc35548f395d1ba5789ebcc17314d1b8bcd9fff4c795551bb6b585ecc1aaa17551600835cc158e1ec706e38266c3f36165b046d87f6c171a621b0b6187b0c10a60c53052987f5c3c3a0b933ffa82ffac43708010bf89a06c3ca2095106a882d443c1209090b8b8295c13ae4872b40dd0fac121e095f0bdf835fc14f27d9d05db859849fd76bb304e287ca4cc8676eb27958e96411860cc30bb99300c14d621eea1f5d9bac1bfa0bfd0f298323c19be09ff06a187bac1bd61773057982dcc3d16091b053c88614edd608772a1a93014951976eb84e2896248d6566eb853c9f3ac13ee17ef05cf9f674196e1f2904e2995ccae657cebb5b59ddacf67a5cfd35d995cac430a4f2b0528964ac2ee669a3055589d7c14d6171b0579837ac19865f2b3eb55ddae3e5262d316b882b14a9257b6b84e29cb8c8b256b6b8b308e44467be5db32655968acfad71e7712db886dadad774f30f3897d2c171a416b245585c5c13ee090f0647829e4c2d5516b94cb9a74ac2d72d713a31505ae180217ed06ea82f542faa0a570bf78257c19be0a79042f98a8c490647630f438261c13360b9b05638301cc0d674ab3d9e973f4d7661e112b9582a34430a0a8313af964aac0d7391119ef8e77cbf570e03054183034d65a088cabd5dfaace15675b33dd5c2004f9260c51058887c44f24671ab0bb987bac11862ab70f4187c6c19360c9d0479827ccaefa1ff305c59b2aae357080105b985fcc3d166caabf55c200410e6169514929fa54f926171b0f8d8326c2ee608f304f98302c3fe60b8b062882c443e226cabafc982602995735ff25805d2ae2d2a29250b8d8226c2ee60af3067993caa915752cb24955c2ae1816090b0bb9827cc2fd652b2af95cc4fc43be0c9ca795c302c1156592aab95c20043d16098b06c582e2c2ee608f30579827cc11561eeb0f95879ac193609f529f18c15411860b3d0690831d2b2570df53af9827d292570c2531e59f8acdc56083ea095d30ac17e17e2ba4158307cdc5776a30fcd82b6c17e2662b8656916746cf60becad15c2dcc19e61ef317ef85dcc15e609f30f758226c1ad654a2a615c8684192608932a659988c11460ce3242e99d0a905708010bf89372ccb9659cb30e5945f45ae267cb0fcd9da8ce92567cb856d82fc41be21e790b978d9dc2d8a0c310b6758f2e3d3629f51fdc8266c18525834a6e5c37f417fa09d7175f5972e100217f128e59672e3ca2095106a882d4490e551cbad659872e62e26ecb2f655fb2e3cf21f8eaf65dd24cbd796ecba1169da8c3f360adb049d85cec3e8e6ccaad65d45f4e5961e7915785cb2e18e63aaea965c5ee4184a6612a165c2b4c16da0a4304465b32eacc60bf133a19532e180217ed3cce825e443426623044982a742f7a0a5906e082fa2fe975663059f57d2e2d861ec304e18370c10a60c53052987f5c131e09df060e878743d260b93053c9312c2e8a0c95054a82e349c96594b0b099692c17fd594b8b0d8786c12361773047982bcc3ed6160b06f59b88c99e54e4bad2582ffc2c26161b0bb982dcc72215a4b849f8920ced467d3d0fcd82b6cce867743043787d143ddd4c4bb78582e342fe21e611c888268410c20b730fb9833cc5e9a0c250bb9823cc15e60913060585b2c1a5608ab052582f2c2f560c6b06c582ffc430a093f23459922c10a21ee138c5821242f120be10f7c8233c10de09790b1895252e3173d110fa4828d419ea09b50b5f9a80c195a543506c4820c4b1e9468b8bf887ffc490676a321169d6c43f3621a10b5f82b6cb3ba77430b3685b241b926df4b245c2e441122499506978246417121e79324a99a741be21eef0698910c2de170c2505c69342c2d2a1e150b8a8861490ca1e8b06c58244c2ee60af305ff85b2c1156)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcad057687a1c130e099b05cd8381c180e088d0b068303416ea09c10b205fe5e17b64b16afcbc2a4cd52e6d950fcd826ec2f760d87234b9da5c164a172504529b65c79ca4297061696ecc585d6d978535879ac1ad617730579827cc18161eeb06c587bcc18a20a510f0887b84ea4609b90b2782a0cc305769785499698cc52e69d2a34bc373c145e5a97ad319da8ad52f0b550f3c8373c145e5292b14bc34b417d94297afee8787af92f0a1f061f8b184dd054c97a98b9ec6ae92f09150f8a82a54524a2fd5044d8326c15e609f3067982e2c4b127322bf8bd7cb4d7664fb3316953c5e145a7b6abb8bc35cc3e260b470fa38266c3f3609db258bc361cb4c62a60a98bcf3941ad63a4130935f45e171a0a793bd35b45e3f3669d2a68bc362c15e61e6b1e725945e11520aa906c45e45e3ffe16590f2c92c6c2fd269cd067782ebc16ca1e95174082a9463722140ab0bd685c10620d8905f29085ab42f1fff04ed8266c11b64c1731cd822fa842f1fff3a0b836c4117e4c1784169cb2ae82f1fff06f88236c13360a3b3965820b4117e09913e095405e3ffe0cc50b62833bc175e1ee5134085c643fa21f9b1a4082f6c3f320d8904029dc4ae7cf17f13d498230c19861f33068182c0cf14644c30f6483142cbcf0a2b049585dcc2de60a6b0b8d82faccd4551e78f458362c171617730579827cc3dd61e6b064d8ac1ccd4546e78b1296b9af5cf22412df156b9ee14e163936739f39ca5cf76c30f6390b9e3f364fa6be73c30043cf26ebcb673c7ffc10fa0d7d0f3e829f479ca0a6b0b35879ac1ad61e7927d385dcc11e60af304f987e6c18161f8b0b658292c17960d8b0f7982f6c3d8e21851c889db0c14a20c51324a931543c22752306f882fc49ef274b323e8834c415a20baf04498324c19de0da3061187d148cce2961048885d9466ed46678b528ae8474995a6785499e89c94cf0d2d059687cb4187e0c010b7687a1c130e0d8704cd82e6c3f361e9b07038301c15b60df105f89fe9c2c8216c115635fe9e18021f210650832329f4f1e792db15de9e15261fff0ba9833fc1a7e63a73341832b42dda1e6d30c358e9e1ae6439b190b5f69ecb4e0ac3041b87b7c2dfe366505975969e10021fff2f9382b542daa1e5f05af87d7c2dbe0bcf2753825f4844e0bdea753d089ced4f0bdf063996a9cfc9a7d1b22e356a9ec89a0cf5066285b1411560aab13af9de74155e1773057982e0cc006171b06f58254c12f2305105818793ae14f1fff0bbf823fc2dae36650b1757c9e3ffe5727046b9e89c2dad57278fff9349c64ca4b27043f9e89c2efd4b278fff90c9c536a4927369350c9e3ffe652718b89b49ef44e08fea693c7ffc2c5e0a2f3d135949e10fe1e7f18b8828bab24f562735aa88682924f087f0f3f89994145d61278535879ac2ee60af306058362c430a4dfaab13d50d4d6aa725d3eee5e89ef84e1fa706f397e6c12fa161723899089e1ae673c6be13c2a4ccf8e1725054f9009c2f3e0c73061297f1c2eaa0a1f06569091c3cda77c70b765009e1ae616252fe3c287cba8e33413be3c7a1cd7fa0d86b3e3d9d1cfa364ac73ae385894e78d4bc785b99666ae78f7afd350199ff43f361ec72f6393134ba8e79c6bae3c30948b8e5d473ba35171ef98e639abce3c3004f5fa6a0333fe87e6c3d8e66c731638ecb4bd8f08db0f6d8266c2cb61787356359b1e2eda0b6d2e639f31c17e16ac7866391cf2958f0c2533418cd043fed62c785ed8361cd7357cc7b45682b6ab98f17ed0418828c41b1209db05ed87f6c13361f9b0b2d827ec3e0e0b470b838371cff861f8d2f2e837742d6977478fef9c61c167d674784fe8375c111e089f0fdf87bfcb28e0d730b129b51c3c7e5d47865694a1ada8f639b056d87e6c1b0e33410f1f5151e14a2632306285651e1bfe0c7304be878fc195a46470f3685bb43d0e0d8704cd87e6c13b60c2533fe5191e157e467b041687e541aaa1755123b8de347f194247aa23826a41bee17f705079c61c2f1d5447bc239611c3dee7d1abc23c7fbcfa35584785499f46c3c4a08a50bcb8347c193e099f0f0f85e7c12fa082d18b89cb2c48ee0dcf0b62879bc195e1719134087e6c2f760d8727f185ae43e1a16ecbac3c33542cce0bf7040f8357c15be0a5f0bef9c61e12fa082d2a8d5861e2fda0a93056185f0c10460817041b87a3c3d3e1edf0b3f85bfc3d7e17ff04be9296aa50f467b043e9321c12fa17ff23899a96a990f0c0134838210418820961067082b843d1209890f1387c9c10ce1e67067382f9c2fce0c1704be8f3948e261e170535879ac1ad677c30bb982bcc13e60c0b06c587bcc57c21ea70f3c8226466820c430f43893443d71690785499a01c13fa08d306698379c1bae088f044f8237c3f7e1eff06c8825f479ca0a6b0f35835ac2ee60af304f98302c1b161ef315f0886147222092f0628829443cf263231fd35a01eebf60cd50b338295c17ee17ef040f8257c1abe0cdf04ef8309412fa3ce50bef829ac3cd60d6b0bb982bcc13e60c0b06c587bcc57c2435aa6fdd75ec18a175fb860085fb412fa4713307d826a410d20c690b9385c5c13ee0df70bfb8243c1a1e0c8f04c785e3c79ca0a6b0f35835ac2ee60af304f98302c1b161ef33a7d821643cf22be10bbb5d3ee1676173b0f9d8266c3f360c5b05638361c118e7fc30f76583ee9af60bed0f438261c1b0e099b05cd87e6c13b60b070bc3878ec110e0adb0b9d87d1c3f1a7d9d3b3d85e7abaf75f7505889e48a9af70a93059685cb416fe1eed0f438261c1b0e099b05cd87e6c2f0e1e3b044382b6c2e761f473b3dd5e6c17e20ca32a65519ee18020a932fcd936ec2c5a0b2d0b9687cb415ce08d70f078343c123e1e5f06af821fc18fe1e7f04bf822243dda1e8704c38266c17361e9b070385e1c1ab60c07044399e6c2c8217ed06c88c5c4145e1e911263825743e6a0a0d06068220c14214dbb86009a2ec10820c4104708338415c216e10f448789c3e4e08670f338339c17ce17e7060b8285cad7717ed18b887a9c6682) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1b044d85dcc11e60af3060587bac15d60cf33d37826a41b520ba90bd487ea4164e0b1705fb8783c161e0d01048e85fc4171a0cc304618d7343fe224030fc187c44e25e09373737c30946e060cc50b62833dcc0061f76bd37c5fc4c4de1609052b82e34d75e0cc2b137c2e34ff5e5f9b1c88888fad8df0b0306d29e1bc90de08d70f079febaf0df1fff0b6b82c3cff5d486f840099ebc1b5217a905c68ef0aff5f0b8d2fcd9e28c198651e719ef99ecacf5f0b8d2fcd9f6bc875e551ab5d7c2c0c1a060953111f9d1c4722143af9a2382002fb5f08ab1e6282aaadb5f17ed0bcd82b6c2e760d7b04238e914fd5e4b1b05d8832642d7a20f117f485bc2fd5f17ed0bcd85cec108e3a45258d8257419323e80bd57c5fb42e7672131f4096972e55f1ee50b8c9e13ac55f087d06009a74c9a361f9b056d834ec2e76084739099b18c17e21659258d9eb9ae15f6d173909542bebf36097d0b0b502bef44e0916bf97c7e6cc3f95f2f8f438361c13361f9b0bc382b1c3e8e7fbcbd97cf39458e20c0ab597c27cc3de63911309354cbe14d627df0f3550cbe2e361f1b044d85dcc11e60af30b258292c3cd60b9906cc8a554b59e0b18b897c29e45f61512f864f937f414f21e791b328373adc5f1f573017538be158e0dc704cd8596c3d0e1fdb1bfc568be18020ce105708219c17ce0ba705c68d9d43d4e0d670f3c93f8c1b760bbb04cd82e6c3d0e16c71a83520be15b61f9b37518355ac05f1fff0b1687d9c19ce0cd704878347c2cbe095f06df85efc3f7e0a7f0b3f9bb3ae79f0a930b3c9466c11aa1665053282b4c1b1209912e715573e14f21f2927995173e13b60bdb0fed8266c3f36165b05a38211c1b8e7ddcbf67c320c18195ecf8bcd9cc6add9f08f53d6782edc3d5266cf853c91b3e171a7a26bd67c79c4c59d5acf840085c842c3216f5056e83272c59f0a7905c685984919e0c2d22cd85cfc1ae60a2535018b184b19f61fd3467c7e6c973548cfaba7835fc1ae60a252027820fafe9f0a6b06b585dcc13e61ef3279555d3e18e6097d27f551d3eec9e0d1d04fe8323c193e0cdf043f820742c3a09930bc9858fcf29e09ff04e2825f4145a69e2bca7c35cc144a404eb4a7c7bac2fd6177304f982dcc3d16090b15f05793ef4261e8504588ff52ec9f5d8f04c78267c13be1e7f0f7f830743d26093f2bc782ffc1ae65b8f20275713e3dca1719300987e6c17b62c613f419e13e15260cbb0bdd85bec3d8e0b59234d82352809f5a970fcd8211c3e8e6a0316309fb0aaf1f0c7304e2825f4b2966cd4adc7c5d14144a1fc505ff821bc18e6097d05169558abb1f08010bf88d994c21e09150f8a82a54524a7497347e8bf542e361f1b044d8326c14a21773047982bcc13e60df30f8587fcc3cd60b8b1e7295eacb91e1ff10bc482a443c427a9cae47c2004a56e17f0a647d4c3c4aca17df05679266c3cda0cad057687a1c130e0b8704cd82e6c2cb609db051d822ec1b760e0705638209c10760c070be387bec58c2720ea987c30042fda5a970fcd87d6c2e761687042387d1c4aca510f05ea85f543faa1781253b8297aa21f21a121fb5843e992e45f6a087dea4ccd4674a306289383ece460a50bb07c2a4c18a20a510f0887b841b720a3905218ea0ae41f519b23cd5483e2fda0aed0f438261c1b0e099b05cd87e6c1c0e1787060387d1c43420c9304498d6c412ba3891061e83032ffef084f062787b942e3242e304cd82cec19f60b47042c823542dd20c65060289e942e2543f7a0ee82b1c1b8e099b0b2d87a1c3fb62c6123b1517deedee080f042f878fc3f9e1e7920fb9275c167d41f786b982894db2a5d9d0fcd9f25aedef0c010bf691ddcd8ee08690634829a41bee0d0f0bbb99ddc1ae61e793fcb87e6c2e7657773f8b830b4141e1e6d065682bb43d0e099b06dd9dddc15727f778b5c8784415063eaf17d85ddde1b2a2564abbbc21f418b16777a4eb85e3a8eef0c010bf682f542faa1fd5040f8357c2f0217cf2649935dc93ae17dea6bbc35ccff2e1f9b0fad85cec2d0e5e7706168297cabc66dfd253b8378c13220a70af3bdfc5c10fa3ce5053585dcc144a49930b2c823142e320d6ea53bd578cdbfa44e306f185f2414e17c77b50985fb2b8ef0a4305d95b1dee7ae17450f2a825541aaa0d95042a941dc80ee0a2524eb85e7aa0ef0a2524eb837fa80ef0a252fdb5fedef5260cc2afdbc20042fe249d7224d82f142e5e0b7f3fa59fe5c8d4662a323b19c28c845a1f9b0f438261c3eb6173b064385a1c1a8e099b05cd822ec158e17c72e5b8f39414d61e6b06b585dcc15e609f306f98302c3e160d8b0f798314414a23f353a9194ade2e1217e1066485d04f5395cb78bf682a4cfae6499b0f36832b4b46e4f37285b8290c18865f370569542de2fda327b271b82264be6f095d055196a6a9e6f0c010bf6954dc9c6e4537044c87c6412ba1fe30b20832d42fba1e33356187b8410220a513c5182b3aaa6f0a43062187f8a8a6f0c010bf6938dc11321f1904ae85904196a164d3cbe82b344c9a0d88a71bc300418b216b906dc82d643d223002ad1bc5fb42f3278370b5e87f8c12ba2487052187b741bba0b5906dc9ab0c13220c1106c45e0de2fda6fd704ee8257418860d7506dc87f3413221e9105385bf5e2fda0a932deb8290c18860ad32d4d82572b7af16b9193d8a6c416b173d7b2ab9275c2e5e179f05bf837fc3cf271d70faa9da8c3f367213043e9fc5c78a2499aa4ebc25f49e2d71d7bb6b821f412fa172f05bf879e4e4261f9b3fcb5db5e180217ed3f8b828b493362a8905bf879b43cf27f97065687e6c15da179b0fad85cec10f60d7b0b438211ce4261e8704cd8276c1c0e2c6139ab82574cb360c4306ba85af43d1a1fcd04c887a4414e21641297182ba42ef17357860085fb4c9ea09dd06ee82f7460326ac30fcc85b04b7f9655786b985fb415265f970ffe8200c180608d30669824bc3cf27f970fcd85e6c2e7642573f8b821f479ca1659053585c642ee616ef04629264a84af0c01061682afc3cda) (ReplayFast.packedGroup 6 0xb8d1b329e89c180217ed0b21821a418d20a8f04ce85e74101e177706129da8c3cf21f9b31fe766062fda0a5d0b2e82e34184a77a6c4c0c2b6cbce1f1818549bea041a5a0b2d04738235c3c1e1e5f043f879fc16fea68104bea5a042f6e1ea904f68361dad031f9b36d765a06138a0a2d396569a06bd9e1f9b06c39057bf503777f35ff942bdc602a3010f1485e5414aa2c610f548cbe413b60ddb05ed85f6c13360b9b0fcd8316c16761e8705dd825ec108e0abb5a40c200412faef010f40836a4175217a90fd482c5c3e1e168f068082874123a093704e2828b42cc228b9397185c64cc86df0105ac9fddc9fc5df018fac9f27c8905ef01f38087c7410a61fd7060e87a4c14ee09c523bf79c078e029c010b5b71c0776024dcb0516821db7603ab0105168c31cfabe09b6d580e4c04122e3ee5235f8c63cfa060b36c980c27157c01e30185c7bb003460308015900b54043d020b170b47825f5ea0209c5051687ca4b73df501be13824db6a031e2105b87540612fae1010f8e85b0c3d861fd7060e878743d260b937480e08042c26161b048d8bd342ee60af3043092f1bc203bc016700879c4138a0a2d5f00d247dbc0308010bf88794412a25bd2e700fd8048d9e0916fb00df09c62e2173704db85c643dca248323b187a1c170e099b0b2d87bec11aa1fa5043291a4c85c5b201858e85c7412fa4dcb05169f09c10ed82018516bf006f44e0a76de00e7004a2fa16b6ce00c28b4fb05ec018b1b82f7c2c2e0bff04ff99ffc6cca172f0f7288bec159e900110c287a2c1b160b8b0bb982bcc13e61eeb0f358326c79ca66a2c800d09fcb0460a6b06b585dcc13e60c0b0f798e4448a8d77ff8f3887ca4b7fd67ff8f1487aa43cee5bff8b309d93ad7ff0c73048a87c54152a16950b1b82f7c2c2e0bff04ff82e3c5faa2925044d82bcc19e61e6b1e729d3fc58c21ea904ed8376c17b62a890f3b8266c17361f9b347e8e444e9567497052882cfc185a0b3b06fd85e6c108e1e110f709323ae9ff68fd1c888abc43c220a51059f85c643dca6723385182b3c1b721fa505218235481ba3162bbbfd7b3c3f360d873b4b51dfed9aa161b113491c6ad6ff1eeb3e319ea4ae6ff57ab2ed989622c6ff1fff16b882e3492b6162f051f82894957e0c95213f82d3c2cf2787f052a8595414ca1fa505d782b143e8a1fb7067785c649f4e529d3f3e87e6c1b12163b0bdd85bec3d8e099130d9509feb45639112087829ac3cd6177305798302c1b167322bc3fd8efca0fd587f85ed85bec3d8e65172e09541fe3ffe4fa72f5f87e6c3f6e1ec70b309fc5c185a08c505629db0c117e0cef05d785c641bc674d0b1dfc2a4c3ffe0be50f7285f9419de1f4505d787da49f4e49bf0fcd8320c464949bfbf3e93e9c1b121f9b0608826ec14715ebfbf3e93e9cca2e1f9b0b7d87b1cb82546bfad158e444e5de572b2e7e52afea5ce7cbeb95fc300413221e91251f50afe10225bfcbe5fd52fc3c521795052a82d54c47d54bf854987ffc3cf25d3f04ca82f942fca753f045f9649cc3fa1fb70fcd87ca42cc20bdb0b7d87b1c3f8e0d89231f82b4c10da0b4f05919043c2c660e032997574fe3ffe793f045f9d4fe3ffe453f2d7387eda8a7f0c2d16175e4fe3ffe59270fdb87ca42cc261fd0fcd85bec144e08d5291f83294169e65e739f387a528c7f0a93046a82f942fca535ea51fc5904aabe0d88a91fdcd7c77e5623f854987ffc171a2d7138539b37c15fe4c17248f822fc145a1fb7328b8276c1bb60bdb0fed8266c17361f9b0b2d8236c16761f0705e382eec184e179b04239c84c1b8e76df056982eb4e3be0b4f2d159979c7222410f39f3829aca65e1e950bb982b645f4971df860085fb4536209dd32cd88fec11d242633e3b5db7e180217ed04769457c4962095d3d578377413ba1f190b20828c413e216cd06a65b37e3ffe64df0fdb97674ca2d64df854987ffc2cc27f170616822fcdb2a1f9b0f6387f1c144e735f056982eb416464add0b1982d3c1c067fb6adafdcd7cd6bf0ad305d692b72e6bf0ae328af54d7e1b120ad30bd692b72fabf0cad0f369057adabf491f2fee8c31aeabf2fdd328b5557e2f5a1e312d9a5157e2fda59130ffa85fd42cb21e353c895457e11da5c76b0afc250ce92d415f8b7687d5415d95e5f84e29d97adcbf405f05aa9617aecbf1fff066a8799c2cae17f70ff78797c16be08df0f6f9b17c3d5216b7051695c7ad8bf571f05169f9342d6e7d1b06129171af0bf0d8d35c15617ebdde705f0f3c8a2e2e0bf551b0400826a4a23d405fbc4f87ca4af3e16270f8b8595c923d579fab8f97bbcaa3609a92dcfc20041b520ba90bd487ea41a020a1d048e8feec3f2a165506aa8b004171a1661197c85b1c3d8e454339718f26486c628b905cd87e6c2ee6097b043d95c0c2e3608f9364f833dc2e32429f0b499120c3eb25e1ea14fc254cf93f245310a98e062d93f62b306619127c12a6281919015127e2d26287abc4fd427c13521727044b85fdcaa35509faf7791c7cce3e0cd50b2b85adc184a479d28be55c7e171a644cb38fd2c7ca63d471f840082ea43f521f17208f52c7eaa360c25068b54c7e1802691f0ba887d441a2e1ef1046d82b6c13361f9b05638361c58027412b48fdc47caa35491f85c69cb2ae23f0801288fc2ea43f52411f85fb9afbc126d5e1f840087ffc11ea42ef0f1985a4c97de09a906d482ea42f521fa905fb8783c161e088f05c69be7416ee5bef049b827147f76287b1df58355458020cf70b6387b1c138e171905cd87e6c18b60bbb055d82d642d720c433d5756fbe3ce26e6eb5f7c30946e054bef8fff927bc19aa17f70f2f82d7c11be0b8d32269f60c2e8a0cc50b6285adc12de719d0557527be3ffe41ef0b7385b5cb5dd41efa3779bbbcbddf0b8d2fcd5bbbe171a51e72d159cbbc11ae551aa377c379c1bae5aef85c69479cb45672ef90c28e444fe9e410ea177c5fb4b1de085d06f38375c111e08df3fd782e34b4566baeac77dc3bc171a7daf21d75c3be10021fff36378254c2e36)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef30fdd879ec3e76712f05289d48cc5c6085905a787da42ef19a11854987ffc152a08c531bf833bc79ca0de30535879ac1ad6515f0bb982bcc13e60ad306058362c3de60bad256e9c4bc14a2752305a7650463ffef3a145d0bae84158a3ce5067782ebd94c20a6b0f35835ac2e321f9b0bb982bcc13e609bb0bdd87b1c18160d8b0f799c4bc14a2752305a787da4ec1d8fe1840085fc5ccc20d7379f082d8413ce1fe7053c82e34bf363ce5053585dcc1816712f3d138249be7c3ade1053c82e357bc24dcb043e93f742c7d83e1865f97cbc74c1bde1f6f0830b5cec20cbef6f0de89c10edade1f27087b0c13860dc30feb8787414f20b8d5cf0bf004185ae7610b5f6e787f80216610f94bd3849326551b0bb9821f43d160c4b06e582eadcdc21eef2f2785d946f420b897b7085afcbe5e45cf27179358bedc30ab10666910c43f6a0918f370c2a4c2e321ee542d0a8b842dc609e335019208c19260b470fa38266c3f360ac706c3a568415a5a2e1844982d1c118e099b062d87eec3cf61f3b31718216417f21778fa70c2314158a1eef2e27821bbc9c308010bf8a5d843ca2095106a887c0414f20b8d7bb0abd84122e551b043e8f3959342c5a10b358224c132e08f306d18292c17963fd522186bd863ce279d1144ab7803eec340af0616b9d8416ad9761853ca9d83cec37f2f34e969d86171abb613d139013c136dbb618f38859843e52b96179b09256ce9567f16f9b0c21f479ca0a6b0f35835ac2ee60af304f98302c3e16499306c587bcce25e0a5149d082a54118a61270f0898c8cffee76f70f579fa0c16ddb96186169b45c108e21a1042387d1c83ba0ac704cd87a1c74c2404f0fef6858614d61e6b06b585dcc15e609f306f98302c3e160d8b0f799c4bc14a23f3531919723bccc31fff0bbf823fc2dce16d7053c82e34147e52e72173ac98394c31fff75d0bc986c0260ceed930c7ffc17b616fb0f6387f1c144ea06104caa5185b74216610f94bae85e7420cef056282ebc3f4a72aeca30f6e843ffe16610f94830b4117ea8611e7298dfce92ee060d430c7ffc14d6177306059c4bc14a263237030d48fc169da061854987ffc11aa17e505f282b4c1b12086d262a9b375b7421f29059192b742c660c9305a78380c10fa6b7f3a4b8330bb7431fff237387edbd74316610f9482315e7418ba1ba5598dfbe74347b324c98c254c6fd93a18562917f3c743174f04678327387431fff04d487c9c3e2e1ef705fb8783c161e088f0f4782e3c1ae60a2558d06568615261e65051992a0b8b431ee56cd06168611aa16fb0fcd9804bb343c9a1044985b8cf1ba669ce4d0c2d1c13361e9b3a596c686809e1ff6e8d0c20043ffe0c130639825f55e4209a906d482ea43f520b270f9382c5c3e2e16f70f7b82fdc2c1e1e0f058787c3c111e168f0f4783404143a091d5050878a42f2a0a5504aa82d543d522c61197c824dc13b60ddb05ed85f6c14f20b8d0b3082714145a099b05cd87e6c18b64543145c9990c16761e8705dd825ec10f60847055d90d8cae061773047cad2042e366c9f067b68287be42093704e2828b414f26e5eef90c79c414f20b8d3e136bc863ffe6e2f729082b0c2d861ec304298294c3fce0c170feb830dc131e09df0f3f830743c3a1e9305c9823fd86420a770f54829e4171ae900e190c2714145a3669366a8586c12360b1b0bb982bcc13e60b730b0585a2c171a55cef290c7ffddc421e5304f382f9c13ae0bd706478337c10fe16ff040e85874132617930bbfaf88410ee09c50516829e4d3c5be218f54829e4171ab200f710c7ffd898294c17a60a0885cc421689686087b5bcc43aa210473829e4171a367524adba704184a082d6e106a8863ffed0c10b73829e4171a367524adba704184a082d5a10608863ffe1fb70bdbb4303b843b421686082b9c1a1e0d5f0517879e50841b4218fff87b9c2e1e175f0b17879e5d0418421854983095d042d0c10f549299bd0431fff0fbf833fc2e3e0bbf0b17828fc117e9dc10fff925c4c73608db066d8266c173609db051d820ed1782606310c2909fc169e56176de08265414ca0d8906d89d05bb78372bf2fd28362419da0be5210962f063ffe0c95066285b14a02e427f067782ebc169e17190fd287da5f5819dc18fff878a43eaa1795052a9945c84fe09db05ed82d3c13361f9b059d8211cf206623f0b6282ebbd3831fff786096bbc2e8a0cc50b62acb043efe0cff0f7387b5c2e1e171f0baf82efc3f6e0cef05d7858bc169e0a3f0b8c87e943cf21f690b1889c04eabefac18fcc89c043e761f9b062d82f6c187616db2fd28d91365830a936860834b4165a0ae7056b8343c1abe08ef0bdb828bc3cf217190f548a84482bdf4c18fff8247da1820b1eca60c7ffc11aed0c10b6b713063ce209c50516829e4171a1f290b30942bcbe5a23072ba77c306171a50af396574307d6821f5504aa82d543d520927048b859dc1a4e0cb7063b834dc1a2e1eb7055b8b18414f20b8d04ed826dc13361e8736af85b14451ef1810f9b7ad0726820c67042b837dc103e0d9f336782adb26830a795a208249c122e16770693832dc18ee0d37068b87adcaa3630c705c68b5c4136e1737163d9da8c195a56630f3687e6caec616ed0f3c87d6c2e76168704238351cc54670a32a0987a1c130e0b8704cd82e6c2cb608bb041d87aec2f8e1efb4b2083254c0c62184cb20c30042fda427f059bbc904e79e0b7506ba8590412ba0811045a8220cc585f24186ca82154178a5a370600bf10418b242bf56207f1062fda0ce923fe8257418864e36d620c5fb418b20a39044c8a31b68830c014820bee042ca217510fa88589c3f2e17d7051bbc104105a17570f36830946e09f04186ab9247c2e8a57e2c820c300410820c4104b08238419c20ae10b708789c10ce17e7050b82e352f02491f0662968bb2f03082d0bb38359c195a57632b5d7ee07b3025eef55c08295c2fdeb380d5c0e2e0413ee46cec5c0ece042e2e46ced9c0ef60415be085f2b319da8ceb0e1f9b0612a26037b03) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc571853ca5944171a36650bbb879e5c3a21e290f54a62c41a6df171860082a4d2ca28fb104b08238419c20ae10b708789c3e4e08670f3382f9c1912947105aa87aa41a4e0b8d4538aecc46cca1ea706b39b6543f360a07068387b1c7c0e9c70c538f98c480461f9b05038341c3d8e0d670549bb1c5906254e3581882b4b38e3c83105697b1c6168e08c704cd8316c2f0e1f3b0ffd9157b28e317ed4b28823d4171a36650f538359d51621e7931519ba8d20623e070fcd85b1c108e0d470fa382e6c43420bbb047d8224cf7ba4f130409abf441b7a7254c7d8f92c5bba2a3b152d882e5c2dee0bef0f8f879e412f209cf05279b26c171a9d5176a887ca469ca3ce52a8d830b4b19e161ed1d8c20042fe20c81054082d8413ce7d3d5ad88249c171a712f3d9797e6b6b63439b05c6be6c410fa5f9ad2d8f0e85ad62aeb158d87e6c6646ac9b10fcd8361c3d8e2ad51b68726c615b6093b0423904ab636308f505c6a86c4163ac0b0d0d8e5945fd629c310b5b7fac72ca236654b28879e4fb4e1736d758e5944122e1e796de882e34fb4dd6b1840085fc52ca21e710f94823d4171a1661595885a043ca2095104ebabd84b19edf50d958e594519620b1d06fe85ff4103a161d0f3c825e43c5e174f41f08ccd4142af430c658c200531620ad50b6a9d90c3f3de4b196309698c3fb61f9b0b2d8211c3e8e6c02cc58c23d4171afdd0d458e5945766247136058bbcc43c4e09174c9887aa53861c0b1cb2882f9c10ee1ea94de8879e4be4def31cb288d99448c26d930fcd8361c3d8e873106938359c3d522f02c398d6a5ce926e830dd98c79c42cc21f290512aa4c416aa9931699882f9dd261d331860082a4d2ca236653b2782b842dc20d670f539b64c3f3617bb05038341c3d8e4f131f0382e9c15a608c523f1a8584154e3ce53a4b909fb32631e277498c9185d061a931840085fc52ca2fe310f28825443c4e09d757b09b64cd19edf50ff18e59453c620be723a7678c72ca2764f06b397a8cdb258e31840085fc52ca227a106889f88bcc630a250b7e934cc19261f9b05a38231c1b0e1ec704cd8316c2f0e1f3b0ffd85fb4e8260b550ffa85fd42cb21e590fde858f412b99c318f3c9f69bd8630c010ba887d44efc60d16fa18e59443e5216610616898d49326160b0bb982bcc16e61e8b0645a5543d0632c616ee86a0c612f27ecae418c2a4c3fa617d30b066c0c6152616b35be8640c6152662a317818f81c130e0ad305cd87f4c2fa60c070b066bf462fda3e07055c85ef41025b7d1855985a33afa3965131bfbef43cfa3cb910f3bb1f472ca20b8d3bff7ef463ffebbd1e5c882bfbb7a316252b4166f47caa20c136ee887c74113a08530ff387f5c11ea0b8d7e00879c43e52fdd18b30a5944ec9dddd18400b0e85a3a20cd5056a85b5414ce17f705f787d7c14f21f9f2ce9a5944171a89d10f3887ca42cc25143043e9e90b13a396510b5bba344cb4dd1d1853cb874323a30c8f5fa878746180217ed7ba8a63441baa0bd50bea87f542cce0a57066f82e35b5a2551b43689a74c3f360c870b43bce430da396511b32ad9442f9ddad1843e9a74c3f360c870b4387d1c19263ce50535879ac1ad617730579827cc18161f0b06c587bcc194616af6a6887add89a25d47042f753472ca2f39111248bd252741c4d1cb288e444430a0c510f089138b31a3516b47a87a3462c72a650d468e594484fe21850f458362c171617730579827ccb135c0d1cb28858e52e21ff51e7a882e637ea3ad510f1777d472ca20c2d05ab87ca48e9dcf51b54d90cbb1ea365fd34e97dd462f4e0b9704fb85fbc3e3e6c9b05c6a7545b6a2bb518f389e89bb6a30cb70f94bcd45a6a20c2d73b08587be6a30ac521c9822bba6a3551b1e72829ac1ad6177304f98302c3e161ef32799675462cc2ed51bd13832db5aa3965104ccae2431aa308010540b2e436aa308010b40b2e432aa37563057879546a2d6a791047aa39452ca20a7940a882f7c2c2e163704ff82ffc173e0b8d1b3285cbceffe96514528879db02a30c737728b2e442dbe0b8d4e007b94797220b8d29c185adb1ca30cd565c885f7b6ca39651532887adb2ca31f570b07980bb4ca38a51058e85c74191e0cdf0b7fb2944a2fa087d385772946ad06db90c528c5fb5d7227463060085fb52f220cd506ea82f542faa1667052b82fdc1b021e9d05ce829e411eacb9105c685f7c10be62a312419a74c87364763385187e6c3d0e0987056d824ec2e76099b05cd82fc411760ac70603b72458d22094f05acbde4484fe087d0649a2e443cb1f791b47e878449fc6b590cbc8fee44c55e517cd3c8c20043d02cb9105c77ee46d32a5ea4ddc8f2e458741db9184cca3f833723cb9140487ae4614ba165d3e8b72e4611ead1a0c5c8c381417d1f3918549830b414be7efd5ec882fb42c9a1e8705918d8937b230a93055685ab49c5e0ad2d6c8c29e492b63ce53597835ab6b23085f524887adc3d5269d323b19598cc5461f9b0f438261c1a8e1f47053c8266c17360ac70603b72458d22094f7b488e44419e61ef30579827cc11360d6b14928f39484fdf691d948909fc3f662925347e9e28c9c1dc6918549a6a4414860ad30f569fb3b35230a8d044682644d65a0d890608828336523087d1e728224c14d617730605831443c2244e33629772462d2a21850f458362c2ee60af30f75879ac79ca08c32fd58330b49231e710f94829e42cc25d8edc48c7ffd01220c25051291c4c2c6e161705ff827fc15fe0a7905c6859843e525d8ec048c7ffd2e2216370b0b827fc15fe0a7905c69dffd6e21f711da8082a436e231e776b88c7aa4f44d97118fffa3f843c521f550bca82954b406177f047f85b9c2dae0a7905c6828fdc6221fb72173961fbc6230a930fff8598528220c2d045f987f43f361ec70fe38289d342285110677a858479ca637f3a4b96d7c169d8511854987ffc2e320de3788898dfce92e0b4f28af9ad7be2231fff043e8f39411260a6b0f35835ac168e08c70bb982bcc13e6099b062d8302c1b16) (ReplayFast.packedGroup 6 0x8f30579b034414561f4b06c58252c2c5e2f493c8b87ffc118af260d594c7ffd77a2cb910f0baca2366530c13499474ca6191ea370c994c2e350651e329864f8337c2dfe8fc8c194c5fb43ffe8d290fce827f42fce17d7460487dfb1a53ce29629485bfd029296294b289345c5e91c529860087ffd62520a410fa88234415121ed705eba052410fad7c8d894c7ffd2ca29e290bbfa052479ca1e6b05798362c5e929628cf14c30053b920c414014738a63ffe0ae7056b82efc12fe9dc8cb14c7ffd745209670f2b85d7c1bbed6c8dd14c2a4c3ffee2290fa98285c146e0cff39f187d1c3f367f97069f788a618021fff4b28823d42cc2bfc940a48f3946cca087d06be829ac3cd60d6b0bb982bcc13e60c0b06c587bcc18a20a513a91aa0c560521f51046882a25af921ed6d814c7ffd2ca280290f7385c7d2e2270a6c014f5b243d129808dfe4c7ffc1bfa17fd05f382f5c193e8fc9840e858759992177eebe4e594597223ce50f1b879ac1ad60d73051282bcc13e60d8b0f79bf72444922f4905c6a594464ca16975b048365c118aa160fee4c345c3d52482f7618677261526965150e4834b4165a08e7046b8783c3cbe0d5f043f879fd0292cb9105bf835cc144a0b8d660485edc3d521eed06c387e6cdb2a26655df8687261002ee096b6487c7410a61fe70feb8277c11eac7d1053b87aa4171abb50eb64c200575920a810fd38599d972298090b0b6eb2761920b1d06fe85ff413ae0c9f066f820742c3accc9043b87aa411eacb9104ff835cc2c4ae1d105c6a59443cf25726e664c23d5972209ff06b9a5944171a1f290b3082895e192326534a78e154122a333571d0825e4b406e1d0f864fefc523a1b0c9fba485e5c3fde081f660482adc3d52965165c885e7c8e260d7305c68d99538120dcefba4e594411eaf5496ea4a2d259722471365a485f7c3d6e0d730f54b4744171a3e64e5a4e402510118b49cb28833542d6ed5490f54825f417be471306b9a6f44171a9c30eea4f302419aad54904be82f7c1ae6e808faa4c295d6aa29288eaa4e602417be0c736944b8a24198a16c50ba285adc12de0aaf0f54b45242eaa2c016b4087b1ba293965105c6b84043cf2ac8905e76052618021fff4b28ae8241b2284490520859442ea21f51066882a242d1216270f8b87b5c2fae0a376084b2e44171aad910b4b878dc1aae0d7362248345c3e52166170049fc5c185a17570656879b482be1e8704c38266c17360a8704138221c6ee27a9b24118253388931625670461127772217ed054987ffd2ca2c0490fce8234c19a60de706eb87dfd97220b8d16b8aa82380931fff49c4833fc2dce16d70b8f85d7c177ec2890b1c823d52ca2d7d165c882e34122a1f15054a85a54524a2fd50b8d8226c2ee60af30b25833cd15e29f715c4864e2615269589069682cb43e5a08e7046b8357c12fecb9105bf830fc1ae6cc090bdb85894a41d95898bf8aa6242c121797052b820dd3312b5510b1b6662618260d7354046a6262fda0a932f77823d59722b28906b9bfa24178617c30fa9a3823fd1396516744a17c4103e0b8d1b32b88239d139689040f82e359812d711055b65a272ca20b8d1b32aa345b512cc092389a4023b513094f0be7859e598121eb70b1287aa5bba1b2898bcfb6fc3a5130c73514464a2730121636f144c27154513765f65c870a263ffe162f7f84a72243d1e9908ce44e59455e12ac89847a82005dc1208010fffa042582120cd5056a85b542cae17f70ff78797c16be16b705c687aa52ca29089154485894fb4d9089cb288304c18e6765f0ba29da9bfe131f290b30a59455212cf095784c223d9211cf098400bb82410021fff4b28a642582120cd5056a85b543daa17f70ff78797c16be0b010440ab824171a785f154485bd41ae608ab065582aac4ebe1773047982bcc3c860b830bf985d2c2e360bf30b05878acfb5e712f052889e842fc259430ba2ac023321396510f6f8b5c352139e0944847242611be2d70c484c20052ca2c109056a85b54171a2c0d0b7a704272ca22d70c084c30043f0209890f33bd0233c1308017704c7a057721ae0986399797b9c131ea92bf1638261a7e0a253b8b6d826b3fa1e7b04bd8266c17360b470fc385b1cec25ba09860087e05341309890bf3bd0235413092f0f3cb302418ee1ea942f8aa3447f4de2098bcf8373c1ae60a25660482adc3d529c09cb28879e4eb2a512ee604c79c518131f294c587d02618021fff0420831043d121ee7060b8285c14f2cb910f0ba6026144a9008f404c28956011a809c404b2026144af170c404c785c2c6edbf0d804c595de2e20bdec804c304d0fe1e009cb28824543e2a0a9514928bf542e361f1b044d8326c2ee608f30579827cc1be61f0b0ff9833cc1716aaf0c3f8c35cde2e1fbf18f3c878bb77e31e79051776fc62ffe17df06ffa59457be20b55163082f6c14f21f9b0bcd8211dfbe20b8d33ff7f7c6b226a5f0def8dc26d2ca2b5f14b2885ee43f720c795c4885cbb6be30b8d3bffb9f448e265a66d2f8c30052de217ecc2f8e59442f6609150f8a82a542d2a292517ea85c6c3e36089b064d85dcc11e60af304f9837cc3e16164b045587fcc19e61e6b05c5b2bc41bfe17ff05c6b1bc32de3173b0bfd8211cb625c6f1d578879dc3d5244232389b95443cf22a88d578e6dc585e1caf1f978a33c315e324752e8d7cbc61b220b8d1e72b0bc418ee1ea9417870bc64b12e8f0c178e5944d1fa9f711c88ba3c414a20c7733918fe9b19e317ed5c788297589e216770f5485894fa2dc4f192c482e3536e2e8f0dc78cf39501e21e714c587a3c6100217f14b289cdfce92e0a5106289723d1c621ff10bc4bdc4301e308f56bb891c4dbba29f71cb2882e3472222d71347e82944ce46a830ebb8e594412aa0b550f5487adc171a2d717ab8a6e442e6d9b71840085fc52ca2615f12c48294418a25c8f0bc48ae84c985a3718fff8229c112e0df7068785c3c151e0d8f52b8835cc144ae570fab8e59447aea0d99322ebfd43cae3c57152b8f2e442f1d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa7964047f9a72ca208f565c8ae2433cd317ed054987ffd2ca2dda96a348317413fa08d3066985f9c2fae08df0f7f87dfd5f520c770f548364414f2814965c88f394171a26650535879ac1ad6092f0bb982bcc13e61e7906058362c3de621851c889151c7f4dd469f2348343ddd51e469c23485fdc131ed328c234c7ffd60d20a890b2b87b5c186e0a3757d4b2e45fb921e36d834c7ffd4f52177f047f833fc3dce171f05af85d7c14f2814906beb3ea35f531e7174d473ea72ca208f565c882e344cca70a70f3cae2434f53d3a97dd487b7d6751fba98bf682a4d67520bc30be187d4c2dfecb914704a202367530a794ee474ea618020c410f338305c142e0a7965c8a00a43c2ddda9840087ffc150209610b1385c9c3f4e1667047385b9c1bce08174ee485ee43f7216a7047aa35455aa1e9a9f354b4ca563520a2565c8878db63539a09054987ffdbd5209fd046987dfc144acb91594477aa7ed52aea97754c29e59c51aea9c75485bfd2d518ea9853caeb23ed531fff0bbf82efd2d530a25559479aa614f21fff6994bcaa5955209fd06fe85ff417ce0bd7719472aa70292087d59547caa618fece28d954c30043ffe9ca9052087d4411a20a890f6b85f5c146ed7c8ce54c7ffd69521f7f7a54b2e441bfdf4a986b9acca369530a930fffa59455652b3290bd985d541ae61e730539833fc3dce171f0baf82b4c158e1ec704e38266c3f360c5b059d85e6c108e08f51e72879f41afa0a6b0b35879ac2ee6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16510f048789c2e2e1797052b8235c2dae0dd7041ba77242f721fb9063cbf9a4152df9698fffa79a43c4a1f9704fb82fbc2fde091f058f8227c2d3e1e9f65c882e7c1ae6) (ReplayFast.packedGroup 0 0x400bb824100217f10fffbe5a42d02))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108)) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b108 : f 108 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 73, 76, 84, 99, 113, 123, 136, 155, 169, 193, 207, 208, 213, 216] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 84 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213 ||| 2 ^ 216).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h216 : (2 ^ 216 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h73, h76, h84, h99, h113, h123, h136, h155, h169, h193, h207, h208, h213, h216]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 216/2=108 by decide, show 216%2=0 by decide] at ek; simp [b108] at ek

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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, false, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b38 b42 b49 b56 b61 b68 b77 b84 b96 b103 b104 b106 b108


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xd4e054e80a743938093b044e004e87c703c77038e0d8e82c700c761d1c0d1d028e008ef0f0e070e868741438043b0e0e020e800703fb703f60df682fb00fb61dec0ded02f60cf6f827b07ff41ffa07fc1bfd82ff00ff43bf81bfb817f067f403d81ddb03760d7680bb073b7833b013b411d801db0fb607b681db02db70eb606b6827f007f6056c1e6d07360536fc04d818da046d04360036c3f580f5a1bac1efdc1df8175a03ac1dad81ab01bf411580e5bc06581a5a1afd0f160716c0c58345a042c082dc1f9815fa07cc0bcd83b300bf40598399be00cc0f4d03a686d300d361d4c0d4d02a604a6e014c1e4d07260326c1498389a0c4c1cfde0cfc044d04260026c3f181f1a1b8c038dc3b181b1a098c018d83a301a343518051bf8223013f4011a0f0c1b0d83430243402183c1b8383018343418141b01060e068303010378203000343fea0ff41bf580fd077d411f801fb837d017d433e803eb0f7a077a86bd073d7c11e801ea1f7503ba0dbac16e83aea0d740575c12e802ea1e740e75819d069d414e804ebc38e818ea04741fb587df03df40ef81f6b81ed06ed407683b6b06da015a872d032d7e04b408b50f9a83cd01cd60b341d35029a009ae1e340e35031a0d1ac1468386a0c340435e08341b7d05be01bec3fa83afa0fd407d5c37a817aa03d40d7d8775037540ba833abe09d4057d00ea87b503b5606d41ad5056a016ae1cd40cd5026a046ac12f801aa1f54017de0f540b5501aa0eaac1aa83cfa01540e55c0ca834aa0e7c0a5580950715418a808abfc00a83f2a07950eca033ec1b280b2a09940195c34f83d2a0e94069586a500a543928092bc1128012a1f15078a038ac3628162a03140d15c0a2814fa027c1c7d8045078541c280c2be1a140a15010a87050105608140c7d000a0ff2e047c0fe5043e03f2c37c817ca03e40de5e05e419e504f200f2c3dc81dca06e41ae5c15c805ca1ce404e5823903d9400f80ecbf0db205b280d943ac81acb02b204b2805907ef707d203d286e902e9603a41da506d202d2f07de00d287a901a961aa40aa503de0ddee02a41ca506520252c1148014a0bbc1f25f079201de876f43648164b01920e92836f0349702de02928249004961e240e2503120d12f05120112866f026f61c240c2502120412e00241fc507e203e2c1788078a0dc401bdfc3d781d7a06bd02e20ce2c1388357a01c41ec5c1d880d8a1ac40ac580b1073141988098bc1188018a1f4507a203a2c3688168a0d440545c02883c8a0e4406458691029140488388be0c4404450422801107e160abc0f8503c20dc2e02bc0b8501c20ec2c1b080b0a09841cbde0e840685065e0142c3908090a08841f05c3608160a03041d058341024140208097bf0702045e802f414083e7b0e02079e81cf06cf70202000287fe03fe607f81bf905fc0f7cf077c037c86be02be602f81cf9059e067ce04f808f9007c07bcc0ef036f20b780379f0ebc06bc815e412f002f3073c033c869e071e7063c023c821e001e60fb807b9019e0e9ef0edc06dc816e034f601b81eb9075c035ce1ab80ab9015c0e5cc0a78197204b808b9ff005c0f9c83ce40e703673019c069c814e024e7009c0f1c838e018e61a380a39011c0e1cf061c021c824f41fb037b305ec009e80f60776706ec0f1e838f0176619d809d900ec0f6cf818f01b6435b20ad81cd983360236401b03eb383d601d6436b016b301ac0eac8356015678056079640cb034b3052c012c831601167042c002c82e600e660d98059904cc00ccfc3530347a02990e4c051ec1930093208980099c3e301e3207181b1982c600c643a301a33c0a30123201181e198386018641430047b81060206400303fd307f403f486fa02fa7c07d0387a05e90cf40f74c187815d21ce80ce9c01d0087a0b680369815a025a402d01cd3c10780cd202680c69811a021a43f50007b87f700ea43b501b5307ee02d4826a01f77f0f54075481aa437b83e530794039486ca02f7705940194874a070a60c28042904140014f0fe407e481f24379007bb06e40ce4827206b270564016487320332604c808c9006407a4f81d206d24169203481d49835201524129002938777079241c9014930224002487e203e2781e206e24171007130ec406c481620262700c40f4483a201a261a880a8901440e44fc19100912088900440f84c1e100e121b080b09c06103a120d08050983770182434101413c041038120c080409820207fc40fe017e380fc077c41be00be30cf804f887bc03bc7c0de035e205dd0e780678c09e011e200f01f71c1ee00ee21b7019dd82dc00dc43ae01ae3c0ae012e204700871801c07ec413b803bb87b703ec40f60376305d801d883b7076c7f836c016c413621eb00eb181ac02ac405601963812c022c401603e6307980398874c034c781b7014c4126201301add82b700b741c600c63868c008c4386039bb066e02188137000c7c3fa01fa207d10de805e8c07a03ba20dd005d1c11b833a200dc09d1807407b441da00da3c35a015a202d01cd183340234401a03ebb87d403d7406a03aa306a802a881d700547e1e500e5103288694029461b5c02510e2805aee085000510fc807c8c0f20172203901d91e0d90059104c800c8c3d201d2206901a91c152005221c900c9181240224406b80123e0f101b110188834401446091001110f080708e06100a1101080e08c18203aba08100d5de00101fe107f003f0c0ab837c20be01de1c13c003c21ee00ee181b80257402b805c3f83380138411c200e00f61879706d8416c006c38758015841cb80cbb0d2e0f3081980698782980297438c20c60046182180018404b838bb83e801e843740174301d00ed0836803177c0b40134201a10f500750c0d4035420aa002a1c1940094208a000a187c803c840e403643c3a401a42052009218048078840c4008bb821700884384000bb0210001087f003f07e07c01bc105e080f00370605c019c104e000e0e1ec00ec103600d60c158039820cc008c1e00c01f4107a00fcec1f380a820640079dc3480148202401b9d811002e7400803f03e039c0b8101c087600160601801e810ece0340e0d9c028102ce0240c110001021f00099de1b001d0100ce0f4ec1a001d3a01000e01c0d3834020a00020183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d29840085fc417420fa104308342416120ca906488242c16160d7306798296c10b63c7105094f0a6133a0bfd16244d0a62fe22fb107844e0a614960af09414c29041dea0acc9014ce5c414253fc98fff823443f9a0f6505694ef2619062b4119e4c8084172523c986b98346a7b930b9b062d835cc1be60e4b052588b22639308010bf882a0417220f9107048242418ee0d77158448b2659620af09e64c284c5e220d429a64c304c3fba0b9b06b98306a619317e905e0483264242094d17a4c5f6c178d374986988ed224e930c6306094ed2616620c6295a4c35cc1715334987a887f0a46930f1506418290c1a36089b06b983bcc1c960b6b1658833525c931fcb0615835cc1de60d1b06ad8a0c2449308d306728b12614260bd905cd835cc3f95284985e182e4a60930e4b05a5835cc1be60d1b05cd82d6c14860a1311c4c320c11a60b9296c4c26241482087b0bed82f6a53132c01079a4c6262fe20b15062a83c2410920ad29344c304c142617dd0751825e412560d2b06b983dcc4a120e5b1f984c22612e608f306b9833cc1736250904ad8a2c2561331b104784cc2617260ea307994f42613920cd49684c3a0414620f089284c346c17360a4304ee8304a421322090521827741a060c131d04c2e4c17360d73052d488261a360f1b06b9833cc14b6085b05c983a8c182520098764835e27fe30e810498835441e1127f184b9823cc1ae60cf3068d82e6c12b60a430609828cc172529f19c78835cc1c960a5b165882e4c19e2084b0525833cc1be60f1b062d8290c14660c129c78c2e2c1a360b9b06788290c18262cb1051982d2c17260df305ad48dc616660a429eb8c3c54190629709ab8c88041b460a989cb8c5f0c11a1297186bc824ac1a560d7307b98346c17360deb05218284c44e3099d050e4f1c6133a0dc305c9891c61e2a0c830521835e41a363fb186b9824aa5f630e4b06a582d2c1ae60cf306f98346c17360beb05ad8b0c24b633a2104e34e6c61af229b1871c82f6263632f3107818fac61716084b0525835cc19e60df3052d83c6c18b638b09658c5fc41e520d2907844e2c6148628b186098284c1d463f3185a982e4a5e630b8b18488292c40620df304ce8316c14253d318bf883e2410920cd5078a82e4c1b862b209098c25cc11e609f306b9833cc1be60d1b05cd8256c3fd62c318509828744863099d06e18a0c614863031864182e4a40630b8b04258292c1ae60cf306f9827ac14b60f1b062d8287414860a1306418a7461b860b9298e8c33cc17d521d18425833cc1ad52ed18476827d411423ad1859e8263255a308ed05ae8d34245a30801065082a841d0134d1846e820ca49a31fc906148244418020a411e4887f5452a2097513c882c4410722551060a8286410620bc092a8c300c18320bb894a8c300411da0a9d1628837046ca308ed06ec838f411b12a518400823cc179634c107404b1461626279104a98be8411da33911ec8822341d6608bd04ec49e4616260e2d0be98343267230bc11d80823627b230c01047682c4c1f060dc1070683d742fa60eb907014ba461216088b06b9837cc13d60a5b064d8eb02792308ed079a8f0441c3a0975040c8f44261230a1d06b9827aa7e230a431788c8a8410b5371185d1828724e23080104798212c1d020b3104784f44611da0b130416828341a1a088d062e8200c1aba0b1104a9829341d660b8d076c8338c18b13c11847682a74105a28109208c35cc1735381186b9836aa50230c010588820e47ac23b6110f0828341e1a23e104e08253247c308ed12f083b64187a29e092f0c23b4117a29e185668c786171a0a4c90f0c300411da0dc112708203479c20c8d051e832f41db13ce1847682cf4107a0ed89270c23b41626090d04198223412a62fa10759822f41db13b6199b0839d41a193361858983e0c67813d61847682c4c78c21fb905018254c13060eb3079e83d8c191a0b8d0406891841782083106514f18618020ab906e08343248c31fb904068293250c30a0304194c1861eda0e2d1e504fe862fb609ba97d0c23b4187a083d07594ee86162617bb063d8276c14760e8706138339c1e6a0f6d05b6838b466413ea1851488c841e6a0e2d05c383db414760d269150c33cc1e353ca186d68254a59430b13043d8361c1c4e08e710908262416da0a2907d683cd43fa609529590c37f415a5332185598254a46430b1307d6828a412a60f3505b38276c1d0d312187d68254a42430e2704738b0041ed93621870a8349419893a2184ed87f1a54430aad04168bf0244430c8307994f08649023b4106a14d08649820d469210c2a74107217b907ae826e240430beb06798256a5f830b351600839b477830b6715e0c276c184d33c184e98380a47830ddb06e34f7061b5a098304c64d7061aa6095292e0c25cc4382334094e0c392c428221c186b983df411fa25009b60c3c541cf126c1872d8eb06490228c09560c2004680217f09160c260c1f2a0eb29660c28e417b134c1868c8396249830ddb05134e3061bb60e069460cbd0411fa2b41164082e4a5e830e4304a183df476830bb305c94ad0611fa284099a0c25cc11e609f306b9833cc1be60d1b04ad87fac7881214187258352c16960d730679837cc1a360beb05ad8f10649020b9305d98b20412862841878182872608317f10fff82fbc1b7e0f089bc0c20e42f71278185d68262277030b6d07b68ce06175a092d04c44f6061d520da904c44d60665020d1292c0c2ca410220e9094c0c22a41ac2099090c0c2aec137609db0bed82d9c1c4e2a81960082db2650308ed053e87ef415392c8185d9837f41a85248186d98320c1285288186f882fc417623f0186e8829025e03082d07b64dc061ee60b1a9380c276c2f753b018600823b410b20e3d0520827041bb13501874a826224a030d1b07214e4061eca0925066a4c40618020bdb04dd837c417e20db11d00c274414812a0184fc829e264030f151100c320c16f13c0186fc82ce25803300105894d0061d020f090479833cc1a9530018439829cc12a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c1189c4bfd61736250906098284c11a621d899facd45446920b931e7a8370c5dea39f586b9839ac4a120cd5058a8d0a25deb17f10725824ac13d60f0915a082c5440113cf5850982e6c1f36085b06b983dcc19e60e4b046d835ac63120cd493bac20041e0208811d3a83df411fa0c9305218346c1e360d7306798266c1096085b06788dd2418253a75840082874636209eb06f5833c41ae60f73051082cc41a62082105cd834ac1b36320113a44eed6100217f10fff8e85410d20c69053487f9c182e17d705478363c129e0f4f066782b3c1b9e27550ff88a3546daa0a15078a838546a6a0d7305c5828ac17360af105098254416a20b8904e183c3c78020ea513ea4d4d61d16099b1a1a8284c18b63dc906f98254414960cf106588313c1a9a082d07c7836d46031343584e18df547b920c130631835341f1e22a506274df5612a224d493eac243c13ca080504f4829147bab0a0707038276c1bb617bb05b38261c7b0229889f6ac33cc16160c909b6ac33541ad60cf304258216c15e20a1304a88270c49ab0c4f100283e3a51ab17f1062a83e2415ca0af115ca82e2a4eab17f1172a8284c17360c5b06b9837cc1c96092b052583c2419e20b150764829e25cab17f11fca82bc41716084b06b9833cc1c96092b052d835ac1e120b15073c88e2419a93f95970a89c5418aa0a8516ca8ae561ae6092b052d8c0c41cf12d958bf88242c17160fab068d833c41dca349505c98396c16b60f7306f9834ac16960a79076483c22692b17f106418290c1cf20d39069583dcc1296371591a283c224e2b351505c983c5419060cd5073c8fec41cd535158bf88296c16b60d7306f9839ac16962924970ac234c1786332504684e856100217f11af2832041f420861072b82024143a31b11eb8827ac17d60af106b9833cc19160b9b04ad8284c17260bc304684d7964dca25e5840083a0412e6213106b983df411fa0d1b052149b962fe21fff045a83c5c166e0d6f064f8267c173e0f9f052f8247c730a09c316528ae94580a0d7304e587f2c12560a5b05c983c5419062065066a83e2416ca08e51ee482bc417b20c1307c58312c1cf20da307b983bcc15320ecb0be583ba412b1206584b5835ac1ee60cf3074d8212c48092ba5878982b94500a0af105c5835cc13363dc905788304c10960cf306b5833541c2a0c6306a682c7c454b0db504168ba62594b17f110928234c17863325046882bc41716084b06b9833cc1c960d6b14924cc962fe20c8b0545835cc1ee60e4b04b58a4961e120b15066a484962fe2242505c98296c16b60d7306f982e2c17360b4b06788c814182524258bf883c54190639c5057882e2c10960d7306798392c3f96092b06b583c6c1e120cd51ac28290a738b17f11ea2835cc12160b8b07d5839ac1a360b9b06788335414860c1305428368c13460ee5069c8ed1419e60d4b041582cac6b0a0f089da2c5fc41b160cb111a2c3b2419213d458bf88392c13961fcb049583c24708a234905218a7c41e360ec90718833cc64020d79054c82f2c17b20c3904ac4e1162fe23585066a835ac19e6084b05e58216c19e20c1307648d5c41af22cc104ac4d6165362081106bc4e6162fe20a1305cd83e6c10b60c5b1ee4835cc1ee60cf306f9825441d160e4b0fe5824ac14b60a8b06b583c6c14960cf11c8283c24162a0ec9066a8941417260c831cd88290a4a0b0f6504684e4162fe21ff107c4833541c2a0cb106a682c7c740b0db504168c062640b0f090718824c443b12c0585c582a6c480b0af105a887f0a500b0b1f04a8880161b6a082d12f44bfe61de60b6a9bfcc20044b820e809dfcc33b415da0eed04f6837b41d3a31c9183c8bcc419e20af11ebc89b64100217f1058082cc41a62247907c489de414260b9b07cd8216c1ae60f7306798296c11b60d6b1e9849de61b86099d10f488d2443b20c129ebcc2e741b3a0a1305cd83e6c10b60d7307b9833cc14b60a8b06758236c1ad60f1b1e988290c19063fc905c9491e610020b0105188d0a260f317f10fff827341b2e0f9705db8353c1bde0a9f06df85efc18fe0c09175c496e61db60bdb04ed85f6c184e08e715404bae652b217c106008237c46720a4b06f98316c142609c30be1820fc2f5e082d06da897a410620a4105ed85f6c10f63d81109048ce619e20c310598822fc155a0d751674820fa627308010bf88bcc419e20af106a883d0468520b150764838c412623fd904ce837f478520a131eb88e8227fb3289906e1887a4182621d906418290c1a360f1b06b9833cc1396092b05e5825646ae121d985c98318c1cb60f7306cd49b662fe21fff1e948f5a4139a0d9307cb82edc1bde0a9f06df85efc18fe0c0905048224c152608df06548a564107e0db5041689c641b6a082d152c4a56610020e8104b9835cc19160b8b05cd880a415e12a59944c8270c2f860f9d12f48254415e20b8b07c58212c14960d7307b9833cc1be6099b0bf9821ac1ad60c5b06608304c16c20ee5066a8385418c60d4d174cc8a647b0221210bed83b1c178e31e0914cc5eec10f609db0bed8271c1d8e31e0944cc200414262ae9062d83d041be63828938cc2004133a0bfd050982e6c1f36085b062d835cc1ee60cf306f9825cc1d16086b06b58292c1d020cf1057883d4412a20ee5066a8385419620d4d180ccefa47b0221210bed83b1c178e35e89df4c5eec10f609db0bed8271c1d8e35e985c6839324bd3094d10648271c4e023d8090f4c2e6c10b60d7306798296c1e3624309574c284c10ba0f9b07b98206a59d308ed06da820b45f820a6d06138389c13b617db0fe382c9c188e0acd054e830f41be93d69840085fc43ffe0ca91b548319414ca0bef07b7833541cd6096b06b5835cc1ee60cf304b9838ac1096085b074082bc414260f4107a882544168209c304ce826bc1972082f0752833bc13ca09e906da820b4148a094d0683828ec2f8d36a9840085fc45e622131067882bc41d020b4106a88d0a41d920c91048582c2c11160d730679837cc14b6085b064d890c41425) (ReplayFast.packedGroup 6 0xac91e844f28e14963eb106f98277418b60c129451c279413d235829051cac3414853f2385c58212c14960d730679837cc13d60f1b062d8ff0c182535238ffe8290a4a4708010bf882e441f220f709091c2ff41e713e2385c58292c1ae60df319118316c4e85322384f58296c75853c2386d18c70a58470aa5075283aba48470cad07994e08e45860b929411c2db460472bc10bdd4808e4b8608009fe1c28cc1d462271052149f0e16a60dc31d7e8290a67870b1305b383b9c66052dc3953e826b44b7125c386a88292412820af098e1c352c16960cf306f982fac16b63ac394e88287255870d0307994cb0e45a20cf09161c284c182617c307518287249870b8f04478323c2f8620c387d1828727e870b6704ed8dd0e184e0f6c93a1c368c18253b43868d82e6c14260c1304e1828cc106609fd05214e50e2fe20e4b06d58b2f41e113e4386038221c120a08249321c2d941e113a4385a883c2254870cd304698f32244870989066483c2258870b13074382e1c13b60a3b05b38349c12a60c2d07b64de0e7742098906ca8fa8465f9338384ae830f415393d83852e82a725b07099907bc4d60e11da0f351eea83a1c1b0e09db0bed8201c164e0afb046c8d9441bb20e99054e8341469070a5d07c24920e2fe20b9b1ee4835cc16a238dc9f81c23b415f608a71c7649c0e19aa0c1304998325266070eb304a948c0e2f760c7b04ed828ec184e0ce71481c8fb41625310384738840e6dda21209f01c37a414812e03876d82f6c13b617db07438848444070f49079a4f00e1b460b929601c300416262a7d05208334417e2367d055d886041a5a09db07568a47257fb0f7304d54cff610aa0f3491fec229417860f6504c24d7f6190636c092fec335460fa0e7894fec37c417e20ab11f804fbf618020df105f882ac474013afd84ee8287255fb091107144cbf616da0f350693828ec170d34fd847687fd461fa0c5d054e4c3f611da0bf5051e87fd25efb17f105cd8216c1ae60cf3072587f2c12560a5b06b58cbb41e120bd91c80820447cfb0b930641835e26cfb0bf11fd08848274fb080505174a9f616260bdb12dc85f6c1d5a087b0473884846dda0988983ec320c15ca0b929fdec2aec13760bbb04ed85f6c14760b2705b38389c1ace3a5c9adec20042fe2097307258c2741d0121bd87c38311c148e09db0bed820ec164e0b6707138259c74b92cbd8718824541e8924bd85a082dc2717b080104b983a0416320d3111ae4bcf612b6381c9b9ec213c12fa0c010476839a412d23d3d876c8b4f619f60afb077d8e4f613b617db041d82d9c1c4e212104b38c3724c7b0a050bf88239419ca0f0905c9838c410220cc5071985f22507b0edd064c4c0f64bba17f0901ec5fc41816090b07358324419aa0c4904704cf7610020e81064c82dcc1ee60dca92eec312417120cd510e882dc243bb0e831f6ec37f414852edd8476830ec41ba0a3b063e85ef4194e0a9c9e6ec339419a92cdd84b9835cc101524dd847283c2271bb0e4b07844a37611620f08986ecf7b416d920dd876d82f6c4b7209db0bed8299c11ce3ded109048d761e560dab050283d126abb09730479835cc19e60e6b068d8352c12b62cb11c0e8ee7274bb08ed07b682db47bda3c5d8bde831f41539345d849182a7248bb0c01047682c4c1cd2096905b483e14104a0a231d0e4ee7619aa0a4306728c0c2473b0b63054e4f67617fa0a1c96cec5fc413d60beb06b9833cc17160d4b1a4e4fa761be62e9d8ff5828726d3b09eb05f5835cc19e60d1b04ad89204705a3c209a4ec3c245962093106784a2763ff20b2e984ec2f841e11209d8600823b41cd20969046c49c7611da0b1304b182d8c12a60a9d047385f6c114d251d93f688482723b17db130e4a47616ce0952988ec3bdc15a20bf11e0e8e3041d75261d87138adb2743b096304a94a87612560a5b190082e4a783b0c010476839a416d20b849c0ec36cc7681281d851883a02603b0953069683db27fdb0f8306a38269c53d927ed8bed8311a77db0bf106f88cfb615a226ec91f6cc18416d93ded85898344c12260dd31cf6c32cc12a529ed87018303263db0a3b0653487b617321fc49f76c2c8c5ddb080304194dbb61a5a09529376c3ac413113aed86f283cd255db0a5d06224cbb62fe208a9059483c2259db218106f84d3b61efa08fd05214e3b61bb23651073e82a7241db0ca911b64fdb61eda2f6d9de08254a6edb087d054e49db616da3b6d84d68262256db0dad05b64cdb613b60b6691b6c200452da09010780837b43fda3bb494b6cf2b46b5a206d1456823f419fa0aed05f68290c461a0d1b078d835cc19e6084b067882bc41aa22ef49036c20042fe20fa104308395c1c020b011dfc8eed41e063f1113444d6b6100217f107be8a2b417420fa104308380416023bf91dda83c0c4d123ed5042d4f2b610020d010440827b42fda3a149456c20042fe231b1067882bc45b9a0d5105a882e241f123bf9118683c0c61120e81051083884104234c907518a0b4645a0d7304958b0b412f1322d85cd8284c16a62c049616c7f2c14b60bd91c16c5ff41725282d92848290c1ae60b1b078d824ac1ee60cf304bc83b2c54a20ae919664b7361002368d13268a3346a2a234905c98f3d41b862e1505a083d0473ea32cd8fe5827ac17b22b41065c8290c6e020e2a9466c20042fe20c5511248c124421227f1172483c2448f20bd90764838c412620e81061c823047fb23bc9050e8290c479209ea9326cf0a4609a0cd3071c8a6c43f960d7307d582e6c1dca0a8505094c1362fe235151646835cc1c961fcb0495827ac19b60f0905ec8287456820b150764837242ffa0b7905c985f741e65368d9f068c2346a2a2c8d06b98bbd41bfa3d0c9646c39ac17360cd5050983c547e61308d86698f4341ae60a9b05cd8284c150a2b0d84ce87f0a661b0821074048c364eea25e49e86c5fc41c960a5b177a83c2417260ced07648f5c27c1b08010bf88cfd460920f09051883b241c62093112388bfd41ae60973177a83a0419da))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ecb054e4866e16c6345c9f4dc21ec1c4e08e714b58848275373bc11f454aa6e2fb6329b86238abaa45370e2715b68b26e4e562ca09a4dc21ec6035249b8bf883e6c7b920f7307c4821ac1dc92f1b8476827a46ca208d9054e83a641146232a9e8dc3b6c17b609db0bed8309c10f6366a988dc5eec10f60c7b04ed85f6c14760a6704538c86e19ce30ea910dc276c2fb617bb04dd8e8aa48370c011795823b25037099905204c06e1c4e366a900dc33c46fd60af097f5c3a64485537eb840085fc416a20f5116844cfae100217f105988ffc25bd722b306fe8c24a4bd736f311854e7ae185a3b1294f5c38d463d70d35160082d9c11ce36eb84ed85f6c1f0e2aeb9f818cbae11da3fcb073e82b743fe934eb9d5985f6c594229ab13954c3ae65023faa9075c30ec14760ca71940883724ed70ca51eb58287413ba0d0318b54f5ae19da099d0741828cc3fc5396b87b68a5ae43960b6c98b5c2e4c16a61fe29f35c20b4155a0a6c9b35c2db41b5a0bad13958262264d70aad05b68309c1c4e09db0bed82d9c1cce09131bd58344a7f57091319d58344a6f5708ed05898398c1ac63a8a99d5c23b416260e23061182a7414c609529cd5c346c4d8129ab90de8e474549521ab8bf88392c11960f09071885f2275572cab079a8caae1626081507a48fdb259570b13074382e1c13b60a3b05b38349c60393f2b9c45827625e57099906cc8fc2a4e57310305894ecae1e0a0a049595c30ec63da0a9c9195c301c120e0d0507c24d4ae79a60bf09295cb00416ce08e706738276c2fb60a3b055d831ec74570bf112098dd4a64570afb04538e2ca78573501079a4b0ae19520b709a15c34541989242b854a87f1270570e8507ce8361260570a83050882de27f970c01047682f6c15f60c47045382a7461fa087d0bfa833d4197a0a4106e083b6263970b551ea54872e5f160b129f65c21ec65a52ecb867a829026d97218b068949b2e1626087b07138239c42420b6d0616828b44f1524cb87d68262271973fbd10de8a92c17e20df10bed821ec1c4e212105b683524105209889ea5c2354703a0a5b15a48c38a72970f8706238276c2fb617bb07138848416da092d1db64a92e114e0e6711c54892e16260b2704538276c2fb60c27043d8239c42420b6d17c5c24b41c5a278b989082622771717fd045c4ae2e153a0c7516c948e2e11da218b1b298344c2fea1ff5079e823741539218b9e2e823b27d1708ed058982d8c12c63a8b854e8208c12a5328b8bf883dbc116e08df064b83c2249170ca919614e22e180208ed07cc82e647e1730d3054e4bc2e11da17e90ff48ec2e43660a9c9585c37cc13e622d09185cc82c52153d0b847683d8c1d660d3d05664e42e51020c009485c2d7c46062ca11569826225c170a1306098db8c178609a319e44c82e594217db05ed826ec188e0bf106f8830041ba22413052082624164217bb05fa8276c109a374291f9c23b418ba0f5d06ec4d7ce2fe20b93072d82d6c1ee60df3066582d2c722536f385898dccc12920f4906f285f94102a0b4905f882aec1d7609bb06dd8276c1bb617db041d82c9c16ce0d7b06a38389c1df60a4704a9899cc11da1fff1369828fc7f6617b505da8c44a4ce71fff056f836b412d93273920887f8a44e70db507968393258e70ce104644d1ce1aea08cc9239c9d4c17e138738fff828fa50e72ad106918253240e70f2304224fece69fa0d0c97d9c3d0c11861fe293d9c2c9c114e0ca704ed85f6c14760abb043d830ec41a539b386ee83cca5367094b07b98382a43670c010fed83bec1482085904ec4eace15f608a707338e2ca456708f31589833cc110628929259c20ec148d38b384768ca047926091304ec822f415393733876882fc415760ebb04dd836ec13b60ddb0bed820ec164e0dc706c38291c48660f349719c27ac14b60cdb19848287254670b9b042d835cc19e60e4b06b58d34a486708ed0fff8974c15be0a3f06da8c3f43fea3d8319e94ef4e2f6a0a4095e9c3384178133d387968253247a70ee10796823225ba7390105c94d74e1cfa376c92e9c2c4c157609bb10c08276c2fb60ab305b38840a4da7094907a48d9f255a717db12094cb4e1ba22f5305204f34e7dfa0ad104c44d34e65da0cd49269c3794623938d384f2827a4170930d3840c8290241a70bf113a9837c25ea70ab11ba9c3b4413112753860082ec464a52b5385898240c14660eb31ae082e4a6aa708ed076d830ec13b60a3b05338329c78ba09129b29c399c4f2617bd04894a94e1c2a0b789929c290413620cd104c44b14e1db60bdb04ed85f6c1576087b1029c2fc41be20ed104d8826224f2708ed04538399c153a0913052e8384a5b270f7505204d64e155a369292c9c30041b6a0dd105fa82c8414813e9384e28295415893693941182ab459da0bb104d88b00c13113c9384768ff8c65020cdd06894e24e185a08329449c256c1725309384b9823cc1ae60cf3068d8bcf41a853b138ff2820ca562709730479835cc19e60d1b04ad8e074128539138be483c225227261304a14c44e153a0e191b284f84e16260bd306f28328a4c270883058182e4c59020a1c9109c5f6c15f6209c9609c23b460260b129209c300417b609bb14fe4c04e19860ac307094ff8e65020dd897f1c23b41626095306d68cf0c13060b8312104f78e18060a9c96f1c930415cd35e3858982e5411660cb3047c82db4578217fa9771c3cc41d8936e39c718284c182617c31b884cb8e1b460e31040983dc4190a0cc49271c8b0c71c70dbd04de8287261c7252304eb4838e580229029fb1c5fc43ffe0d65066a83454112a0e05078485f3416a20a49049c83a1272c708011ee4833c449060f51140e4b98e1b6a082d06064998e2fe20c55068a8225450c522639c088331278c717f11658833541c2a0b151431c38141e120b5106c24fe8e1eda0b6d06168f2824f4709eb052d8e08a574708ed046c8276412ba31a304718be847c8617db04f34c68e11da0f83054e835f4164e09db07534ea8e2fe20e6507024ca8e2fe2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34f785828eedc703a20f70ffc8e8da41ef0c7915db8f1dc11da0f5910758d9dc44962c87130385f6c74fa0e671f6b8244c1a260e15066e88e7414dd3677860082d7c437a1ff50bfa837045b253c778600823b4196a0ab505c0824741a3e0bf504028211c1c320ddb06bd4eede594e0a5a95dbc300411da3a37175b832d4156a0d1f05fa8a6de12fa0f8706238e4f4148d2eb79f9b85f6c188e08a707338a92c74fa32811f6b8244c1a260e1505af829bc753621a69f9bc389c11ce2121164382db47a6e0b5f04be8f4f27a6f20eb06ac8f7b414ce096704ed820ec164e0a47171bc2d7c6c6f1ff518ab85fd2746f0d2f05978aa1c1e5d22378600823b41cd2096905eb83a3c1a9e0ecf05e783bdc17f22ed714eb88f5c6e7a1ff916d348f5e6bae373d0bd987f3a6baf22d11b9e8a85c3f9d29d7904e82bec670e0a4e9f6bca65c74b52ed79e8b834941e4a0c8f04478213c12fa2d3d066c827543faa0a4f10d38b21c184e17db04ed8241c110e0b67122e4ad5e3fea17f51aab8370415ba319a9aabc30047cae0ad907908290262af0c011e2b823b27caf08ed112b87fd42fea0ad9063a8c95e197a0a9c912bcd74c11d93c5785ba8ae2a58af3897124b8c08c7455385785ed85f6c59362ca105ca8b80a5f2f0da504074de5e11da0b130fec8c39c19f20b83059e8b65e12a60a9d05968348c5dd929978735835ac1ae60cf304b98392c1096201a9d4bc2f6c552f0afb04538b25a452f0b2d1bb34f25e140617b8964bc276448360dd8924bcfe8c1625389785b38339c13b60a3b0613831ec16da2e2707b64ec5e11da1fe9157683762462f311704764f45e1dee0ca50fe74d45e670e3100928bc38b41ada2de31f764c45e3fd2348306ec4f85e1be60b03174e4d85e582617fe930bc20c41cea094c950bcf05c13e630891f4e4f05e12e609f306b9837cc1a360b9b0ff58304c142627c304ce89fc24fcf08ed059382a9c76cd33e7849882c541ee20cd51aae8ecac75ce0bfd07a283c6414393ee7866a8239415ca26e785ec8f9f275cf17f104218334c53620d7905c98d7f417920f330bee82a6261cf0dfb0bfd8849a7ecf0dad05c1826326ecf2ad104018343276cf0abd054e4ad9e11aa381d052d8256c16b60d730679837cc171608f3138882d2c5d4d2e6784be82e9412252667879085fd274cf0b27054e4a99e41da08369933c862c7b35226794338b98a78cf20ed05974b19e180208510728823dc40cd286786a3893041ed920678416836d41c9a2f49109049e9e13d60beb06b9833cc17160d4b11644b69e3f9e0b0f0bd9883b2734f0d7507274a69e155a2fc098d3c399c5eb521a787b688c0c74f52ea799f5833c26d4f2327111d8284c45860bc305c989e8c594f095b05ad835cc19e60df305c5823cc1696201a9793c2074183a0f5706bb8becc141e232785cd8316c49060d7306f9834a412e60a4b1cb14849e3fb20f789f13cecac19892e27851689e026c4f0e4f044f83d7c550e1fde9913c31ec46060a3b06738b002684f0b13043d8389c7b020dcd05e6829b27f8f0c0117e3c7fd42fea17b516c94ef1e7b022ec70bdd4cf1e4b822e9114e089b1a5b8f0c0105ed82bec188e09d90bfa87fd41e423bd29763c276c128e2e629363c8b444b0d3ac786b9825cc45a132c785898bd1c1b9a0bcd1863887ec1cda0e351d434c31e166a0a351d43829b25e8f2a87051a89fea4e8f0ba906d2837c2568f0d7505fa4cd1e131e0b4f04e785f3c149e0ef705878b21c1b4a1ff911094f91e15760dbb04ed820ec1db60b2705238ce6a448f275b1a238911c1be1344798238911e1d760ddb06e38cd6a608f0bf112c98cd6c5f0f23c104234de1e1c4e2f0093c3c2ab468e53b8784f58296c4c2533878bed8b21a470f2a87071f4f61e1c4e08e710714d61e700e0f1e92c3c5fc41d2225810bf083c245d7629811c718dfe24d0f0db50ffa4ea1e55360e269543cc96c650f2c870bed8f21e188e27ba9643c239c6ff534878600823b41f0e0a4707238276c10760a3b076d82c9c1b7609fb0520837c41a4235d304ec4d41e180208ed0bfa87fd41eea0b7505da8acac1481360798f6830ea4c0f22db192d8b00416ce08e704ed85f6c1f0e08a71ecd4e01e17ea0f8706238276c2fb60b671bfdcb0047d3527fb9ec085eec6dd6087a99fdcc96c51f523fb84858ba441ae609eb1c71497ee1a96377b14e04a7ee2fb60afb076c487ee16260dcd05e682d3c10fe0e7f061f825b445f70c2707138276c2fb60edb05938bdea51f731eb187dcfa6c449617db17bdc311c6735377b98e88e38a4ef7387b06a14edee2fe229c11b4e8cbb415220f61078482c546056092b0695835cc1ee639aa973dc20041d022cdd04d04e9ee67020b6c953dc3d1c118e09db06ed8309c1ece2902923dca1ec7b01387b9cdd8e0b250f717bb043d8276c2fb60f8705ed89eee114e339a9dddc25f41be92bbb8bfd87fec13b60ddb061387eec1ece396a9cddc250c1a860d031ece486ee1dee0fa51b9e4baee100217f105f587fac19e60df306a5827cc1e1229810740492ee14060d0c9c5dc2f241e1128bb840085fc413d60beb0bf5835cc19e60ef306058242c17160eab07358352c12b60aab04c883a4417262663066a82d941aca0f09047083b244979223b84f582fac3fd60d730679837cc17160d4b04f98806a7fb70c010476826ec11f60afb04538399c6456279306f882a741a261ff9066e83b641a4217c5062c4bb6e188e2a4a9b6dc20b41b6a0f6d0ffa8cb6e4fda0e26916dc892c7d36325b0bed8311c7b3538db85898344c12260c231cf64fd6e1ea20b7097adc20b47e8630ea93adc3b6c13b609c719adc20b41b6a0a4c9eadc2c4c18e61fb304a94956e2fb608e7160089b2a62b70d0d1b2d8251c66da2c009b2dc3db468420d0c9d2dc359419a92a5b95fe83e2a64b70bdb12dc85f6c10f608e710e58848270b709a51a954a16e11da082d06da82fd461fa0d75054e82e3414ba0a4c99cdc23b46ba63d9b8600823b43fea17f505da85ed46337) (ReplayFast.packedGroup 6 0x249aa9e0ce8ac2fed63c1b480829c4ca027340aee0cd61c1a3d6dc1a96093d046f7e55c184008c83c1d221fe106088baecb5820d73068d8250c4c260b03072d82d6c143a0f7306f98b7ac1c160b4b206056b061002097305058392c818152c1840082ecc11aa381d11598c83c14b60e5b05ad835cc1ee60df304858382c16960e910ff0830448183336f07405fd063f820a9104a08b9ea9e83090b0445835cc1be60c9b135f5ed06175e0a6f1a8b82d7a96830da512f55cd06693617db05ed826ec16f60afb06238229c1cce0bf91aff9a50417ae0d4f28a05a50655ee3eff340094506b30208d5072a825541aaa32ed15198392c1a960b4b06b9833cc1be60d1b05f582d6c69da778124208abdce8820b5f06d293402e8830da5268085f7c644e35931c2d95404175d48418600823b41f4a6f8137809fe06196a0ab51d875be0616be0f1f1c655de06149e21a706138289c13b60ddb05b382b9cc70221bb0fe758e0616260a13060989f0c17260c3312718254c111e0e2d05f28ed0ab3030da5157b8b15c1d9e0a4f19139ea0443761fcf045282c9417e20df104478cfb4191d7a8190dd9ca02b5030eb1074a87f1295030ee13e805ca063f9e17b305f8837c4d9020eb11ba95b206191e3347104e820141c2a0d0f05e88223c1aca0cd51519839ac14260c1306b9827ac49856f01991382fc470b60c0104768c8ac100a32811fed8244c1c3a08bd076c827041c317d01849685f9411916d0186b28a8ca9a0333fb112b8b8daaa032e0b1b1359406179e0e5f069f8ee7c1bbd69019f9f83894186a4a0107a183a4c13260d77050782e941d4a0bff043785ecc14262f271d6382e6a94030bf91a4d85f6c17b60c470453990041dee0bf70ffb8ce6c2fed6401997f9c00417ae0d373400c22dc67360ab6b800c32a47bfe22d1157b823cc19e6095b11ff88dfc4efe0d4f1f7f48ffe1d1e39fe9effcc7fc6dfe35ff8747825bc73ff0f6f19cd833ba63ff0d4f054f8fbfe11be339b041f4dbfe75fe17b3187f4ebfe61fe2a171c7f4cbfe1d9e085f071f8ce6c1dbd34ff87358eb1c757d38ff9b538d5fc584530ff85d2883fe1abe1fcf079f8cb1c2fbd277f950b82e941abe1fcf13f748dfe2f66381d05d2825fa6aff08010bf88d1fc15e20cf10698838c41d020d5107848392c1ae60b9b06098284c1f463c229a3fc292c1be60c5b06098bbbc1425207f84f98ac4c5bd63e169bdfccbb41c960d4b05a5835cc19e60df3068d82fac16b629129cdfc38a4131129bf878d8326c19e60df304258222c517d26bf9dc38250a757f0e6b06b582dac1ae60cf30779825cc10960f0b145fc33c46c7e0af0905fc276c138d3f3f911b8a4fc647e0a9f199f4ecfe114e0e671b654ccfe107e224b192d8b21c2fb60c4719cd8237a527f096f1a4d85f6c19de385f07b74d8fe10020991074882d046619323f840085fc47bbe0b9107c8834dc18ee0d7704eb8c72c17f20ca919ef833dc116e2bdf976e88b7a67bf0ca516c783dc27bbf325f1d6f8be7a6bbf3b9f0ffb4977e553639df86c38389c42420b6d05898b26c59420ab311014eb7e194a0d2507928ad7a45bf2edb10de825f43fea17f50bed8389c11ce212105b68f7b414ce09db05938c55a56bf2d5f06af8347c536e2af696afc9fbc693617db18f78229c1cce0baf05378ca041a26091304918288c4e39325f942f8397c693617db069f8377c70bf0bdb1e434a17e7f3e085f11c383b7a7f3f339f17cfc2fdc3fee17f71dcfc892c44ae22da99cfcfbbc17f20ca9075088b441942097305b9823cc15e609f306b983dcc19e60ef306f982e2c1cd60d1b06e5834ac17560adb06a5820ac12b60aab0ff58e074542e231f157b887bc188d231f8bf889fbc693617db04538399c5db63ab319408344c12261ff91d3e82cbc4ef60f1105af8869c64d60c2707af8276c67ce0b6707848fa2c7dce0e15053749fbe2fbe2a87079f4afbe18020bdb057d8311c114e32eb05208895c4cce0ed898f7cbb6c43df17db1a4d4fbbe17f236ee9777c3e8c7c4536ef84008ea3c6c5e0a0106548ecbc74de3b6f1c0e8296c16b60d7306f98242c17160b4b05788e5bc19e13b6f93678f9bc155d336f8bf883c241ac229810648836341c21396f840085fc416820d511b8a4f9be4d961ff90bed8e15c5e9d3a6f840085fc42f6620ed16c78da9c15e20cf107a082d041aa238af06b98392c3f9609eb078485f641d920c91068582c2c1e16088b07b9833cc1de60df30715821ac1d36085b05b58326c14260c13195189f0c1dca212319a44e2be2fe2090b1187832441b1a0ec907088a6cc1e113b2f8600823b4196a0eb506af85ecc5b1e0af11365825442fb60bc70726820b41e3d362f84008ff3c1abe0ca90bd9883b4542e2d8f1b5383a0415e20cf10518834c4429d3fcf865489f3c2f663bce93e7c9b3c459d3bcf95b38fe3a579f080104f582fac3fd627a706b9833cc1be6090b05c58352c13e60cf115a783a024d9f20ed1d67c5f7c559f3d1b187d83cfa459f080113c783a047a9e2d8f055787fe470ae229b0bed8bd3e188e08a7079f8ce6c2fbd2b4f8bf8828c4551e0f089ea7c2bc419e20b310518834c47f1e36a710a7ce93c1ae6090b06458aa3c11a13a4f8bf88392c18d60f0907c48aa3c16160f0b067983bcc10b60b6b13814fe3e137e2dc31ec783cfa4f1f2a17055787fe41e7e38571ec7cca1c2fbd2d8f85c58292c79460d7306f98316c14263f2319114ba3e712e30ea9b47c229c1cce35809d47c32a4691d2a8f840085fc417120d51198683242691f0c0104768b03c561e0cb5055a83c7c590e17db06238ec3e77760d1e9587cd3ac4c1e0b5e9187c20042fe2090b05c5826441d220af1067882e241682082107648ab024c1f224b164385f6c634d320f86c6828445d220e909607cd3dc4fee0b5f078f8bb74437a097d15258d9dc2fb63f3693fbc23b41626224b164385f6c188e0e67157b8a92c175e328104898344c12460a23054e8869c14c62f6c957bc300411da0cb5055a82fd41a3d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3aa31c15836141d0a0a1d05e1833a4172675a111b850a262fe27009284488b4412e608f306b9833cc1cd60d4b04ad83354dc120b651121542269e120d730fe5824ac14b659f1298453c2617160e6b16158335412a2096506b2828bc74fa23d31e1554c262fe21fff04b98392c11960aeb052d83c24199209893704833541ad60cf304259082458560f511ade85f241c6608acb704c2c4c12ca0f6506b282e4c145e3a7d061983b841e6a095335d08280c6f0142098400830041096085b161587f8c12a20f5104e183a044bd217c1073a82902e0130c010bf8823b416260baf2b78835cc12e60e4b0fe5824ac14b622d12cf883c24199209890fe88379411920ce10520821c41dea0acd05718338c153a251704a9567c61b12303d04c483a543f620e2906f082c4419220b2f07858bfe47dcd56f184858322c17160e6b068d82a6c17360cd504b296dc445a20f1105b9823cc1ee60cf30665834ac1dd60d4b04158256c9ee217c91945823947dce0a2f1d3e8bc6c165d4f718fff822b41e260e3306998828c3fc55b718400830042fe22c2b07c498dc611a20e4105a08290419220871077a82e64c54165718bf8839141a0a7a3105d797ec4b0e20a050795822ac19560aab06b983dcc19e60ef305c5839ac17360ccb07758352c12b60af30bf58335445a209651615825441f12084507848270c98a21fe2ac38d86c41ae60e4b0465836ac15d609eb052d98ec2bf630c01050a83854d1620b2f144e87f44106228a304c4829043fb20b1116c158ec611da0b1306629314415460fa306d18ca2c143a0b9306c483a741aa60989054e88b0412a561b18400823b41626090b064582e2c14560e6b33988b0ac12a238d305179a2c419aa096504728211440e608d104518254c16820a9d04c18324415ea0de104c65a2c611da0b13050a83854165e289d164b83cd4762e0be5054e8be8412a567318bf888b4411220f11065082a8416e608f307b9833cc19960d2b05d583bac1a96082b04ad96f841e127631050a831541c2a0d1505978a2742fb20b9314518ee2c145d7631866283d147dce0fa319ee5e8c62fe26dd12e088285413aa5031116883c4412e60b730479835cc1ee60cf307358332c17560eeb06a583354b7c22642a818c23b4cec20e9d0be182a7495c2365107b496f44651666d13f688898ab7a30e4b05a59e1841ae60df306d183aac16b623fd05c95b7462fe25e913c689c3441b466ad13f6883c241c960b4b06b9837cc1cd60b5b16e95fb46cda20d73046582bac13d60a5b262859b4617160e6b161582544fec16ad191688328415420b730479827cc55820f730679837cc19960eeb04ad87fac98a178d18bf882854122a759107845c346eea222d104b9835cc1cd60b9b066a822143fc57751b12887f8c190a088516158ad2485216b51861a83b542faa0ba506d283a94154a20ff0bfb82ebc14de0ecd06549ee84155a50912e0897a44eb22328b06648245413126f9106b9825cc11960aeb04f58296c45a24c51312887f8c190a088521485894618b62a3306f983c1414962c2aa628c23b416261fff07d18368c143a0b93045683a741aa617c9054e8254c1bc20af51ee05be4618020e6b05cd9fd8419aa0e490be8822141aca0a410ff1828bc1dea0aa304668bf8c1f1a0a031cf55d6461c960d4b06b9833cc17160b9b047982fac45a22c2b064290b84fd2320c30ff157a463ffe0b6505a890a441ae60b8b07a5839ac11d60b9b16158335411220d453e5050a4612e60a5b11688b0ac10960a4b0679837cc1ad60c5b066a834541a8a59a105c95424610020c010618834c41c62731106b9825cc1c960e811945839041b120a41157e82622e6230c010bf887ffc1cd60b9b350883c245582094b06a582d2c1c820f730679837cc14820eeb056d82fac16b60ef5065682b3415461fe30be182f0c143a0b93068a8ab0ad4230d8905b28262419aa0e29070a82c44165d5c118fff98f8445a208910788835c412e60b730479835cc1ee60cf307a583aac11d60ccb05d583bac1a965be1194582d9414926ca106c256f863ffe0915066285f241b4608acb1f0c5fc411da1fff33b0833b41d3a17c3054e82bd485c20d7307258272c1b560aeb25708e50c1e120cc9048a8331415460da30566822b418e221ab0be08204419314ae185b282d4416e22a5b06c250b8617160e6b068d82e6c58561fe304a882d4415460da33fb08ca2c16960df305ad8ad4c7dba0b92bfb0c3324122a0989066a92a041aca0a2eb3b0d0584122a7561050e83e8c198a0dab06b982e2c1cd60b9b161583354150a1fe2bab0c27ac1bd60beb06b983dcc19e60e6b05d58256c72023c030662505862fe25a61050e827ac17d60d73067982e2c1a963a431615569862fe20fa33c3083c2416a20b7105c58212c1ae60cf306d582c2c7d263621044c96b02f0c30e4b04a582d2c1ae60f7306f982e6c17560b5b0ff18d0ac50914fa18bed8de1aef430c352bd0c9b2c2fb609bb162b5ee862fbe0ecd07af5ae8616260ad505ca8de0c47a6095307708a18414060c4d1b2d5d6862ffa0b9307518fd8ca54179a184018e24ab3430bc30ff15a6864ab60c01047682f6c188e08a7112b85fd43fea1fb5043a8c66aad434f41103f88b44ab817aa19f9583762b5430afb04538fc0c44ae3f2aa950c7f0c3fc562a186f08228285430e3512955f28614921fe33650c2f0c2f994ca1b1e0826cc17aa0e35069a8b0041ce60b6707b38239c19ce09db06ed85f6c14760abb067d83e1c1e0e0bdb0453831ec17f22af7319082f5c9a0208b6b190c83fcda420ecf268083b7ada43209d2c9082c94114a0ca518f59ed042fed5921bf109788447fe6e21150b88b449a0253c0bf10d34041bbd5e21a7109b8869a0208dea710c8ffc5b1e2a171d15823b49a0217f71e33832a46afe0cf1154b829bc18620e9905128ce0c11b1742186f482fa4761564218652883b4542e2d8f1a7f88c3c491636a714df8d5fc15e20d731d2789afc12860d4304f58386c14b632a31c3d89dac5486) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6905b4836041a3a322732dc836d4105a380706ba82e34740a0a4d076882f4419460989053982f4c13a60bad10d38c56c144e0ddb079d82fec1a8e09e11731836e41e1a09d5389c596e6e5720ef106da820b41da20bd1102982624111e0b8d072796a04149a209d06478270c668e08050431838541a1e6d010ff15cae61b6a20671d0282d34700d7cb985fb83bdcd3416cb986008214418a20a510728822241bce17d7047b982e4e6720ca93d9c582e6f6720ecd04db83adc1b6a082d0556835d41c9a25b106665ece61bae0ba906d297b6413e17339950b9f4e41bae0ba92f1c5f4e6dc7222d11abf828d454ce0c37075b8bfac1b6a082d0583882fc1c99713984b68309c13b617bb073d8e6fabc730cb7371ccb19c1d6d4e39954382c7aec730ced10ee558e62fe21ff105f09a362f4730cd506628239451b94a3985988e9bc1d015239becc8ea5ac4730c0104e882b445b115c398bf88346c1e360d7306798392c10960f0905a882dc2d0730b6706738276c14760c27063d89db2ffb35dd904fb85f9c1bae53d90bed82f6c15f608a7112b8c7acf54209351aef54f6610f608e71ec08b0046bbd5dd985d4823b4a3b275d984cb8f61c2fb60c4704538895c2fea1ff505ba90e62a3b30c0134d08214417e25ed984dd9bb662fb63d87075b5db663ffe09cd07cb82edc1a9e0def054f836fc2f7e0c7f386c8237a85b317db1a138d26ab9b30b130bfc9ae841e6a1fe50bf28254c13120b111fb35a36611c20c90a46cc9fb4df3170d9b4d0828d4126a27faa06cc2f6cb5417f5985d293d62beb3080106108a0f29eb36f990bed8229c1cce311b1ec08bd6ab6b30b8307595ad6617060d8307715cd6618020ad9047c82be43fb20d111f015b56611da0b592f2c830f41dc60a9d1af182e0c18ba0e5d0fec82be462b60b11077082622bcb308ed252c82974153a0d83057a82be4159a0b110688831c294b308ed05899b16417060d8304a99e68415396c59847c8cf0c50c21fd8aa2cc300411da23f3052e8397412ba20c918ad823641582281aa02cc21ec8f317f998497822bcdf333427164353e667cd60eeebbccdd08411d95799950b88b44c841479987138d09c77015b998600823b4196a0ab5074f8317cbb81439985da82a72fb3317db1cef5766663d625deb6ccc2aa413520988baccca8044bfa08111820516661aca0cd5078a8385417263aa30bfe82f0c63120d84bf4cc300411da098104e083b64ad3308bd062c59a6618020e471a43828ec138209fb06ec5ca663ffe0cff3d8c82cfa85331fff047f89704195d6c99860085f941bca3e13070c8370412997899847682c4c15fa0efd07298b98c128e221b05a35fc667c8e274705f883744690e1ff5338cc964c6c0e2256bd8cc23b41626089d064e8330c1d86224705ef50c664a3a0df4be8cc23b416260afd077e8899c13bd551996298e42aca330c01075e87fd42fea09d906ec83c841b820a40b08cc8c0c16bd4119847683b6c1876355304ed828ec1f0e0ca710c587fd42fea0bb5079e82a72e43309db041d82c9c148e3266be0cc3004148217b505fa83e1c148e09db041d85eec1b762472b40cc37c41b760db5300c540661b6a2b46b00cc92cc17e94019845b99fa41ce642a10bfb9ee8454420b5eb3f4c237c1bbe0edf07b79afa669360b5f06c685f6c5776224b192d824ec16760cbb047d82bec180e0907044383b1c178e082705d38319c1cce2303153d8869c184e0a2704938349c13b60ddb041d828ec1cf60dfb05b383b9c14f60bfb06438351c134e0ae705c39ad44f1d22e8f0bef5e3a618020de32bd085fdc19527ba1076682ab4105a5cc90618825c49f924ba905d7919a414de7d6904ea9bea41b8a08d905e285fa450517d698bf892d24c3920cc906e483b24146209890fe883794950208c9079a828bc12c2289d06488242c1e160d7307799d4a416d63cdca334c23b416260e4506829bea4e8d21fd106f28211440e608a304a98f42c153974698600826241c520de112688244416220961052082cbc19220e410485835cc71796fa9847682b5413aa2317054e82bd46ca20acd061e8bc2a97530801060085fc4160a09052c54829bc1a620e31284882754cd520e6b06b9825cc1c960e810784839041b120a4104c483bd418520f9505668bb441dc566a98fff8335472020b6506b28ca2c145e094b05a59ae841ee60df3059783bac15b60b5b065682e4c1b462220ac54c5fc416260e4517f582cbc10727a290664837241d920a3104c4924a415aa09d504ca8254c1aa6752906b98242c1cd60c91066a825841aca3c9705175d4a613960a5b066d8a87417260a990bee8e6ca92530c01047682c4c3f8a0c2507cc82e6419c60a9d05208254c655617d114395e8a62fe2442907848362416ca0989066a83a541c520b6b06f0893441de609610785832428853080107258252c1ae60f7307358262c19aa0cb106b2828041042203ca7e4c30042fe208ed058982854139249c905d782414a1220a6f0fe2830941f320b99067182a7414820953053a8200c1a46365b0560897a2939366c9053792d24c393328b07258252c1ae60f7304858262cf5920cb0b364c39141a0a5fb0bd64c2004180217c104108290419220831073a8258461915cc9b2b8829bc85120a15062a94524175e4b492fa48ca2c1c960d4b06b9833ccae9208f3116857d2619920b1504c48a27475d9574984008300412160c8b05c598dc458554b49860082c4c1b1209890fd8838a449a2091105208985c1cea0ae107918228c7fda095304468338c1d6551498bf882c14120a43893dc49312458560b8b06b98392c1e560a5b07848ea8c1b124ae104c482f0c3f620b9317f583c54165d4c4987a882d4465162ac104a58352c1ee60cf30ff9829ac1b3608f3210482a8c12663e43064a8318c123217e105ee82482f7130cc9058a82624165e289d074c8ae8c755543899168835c415420973047982bcc13e60d73067983bcc1be60f4b056583aac1cd608eb068d82a6c17360d4b04ad82aac3fd6) (ReplayFast.packedGroup 6 0x56953bca9b554195e62d507258252c16960d7307b9837cc1cd60bab077582b6c16b639012b8a82e4c1c620da306418908ac5ab0b1337aa97d541b460fa305c98354c72020953073582dac10da0d7307798ad4c13d6089b0521837f414395f55b8729eb92deab1fff052d8396c1ae60f73073583bac19aa390105b29c39460820da3071882044115a35f2b6aac20041626659504c4836241e5a74551820838c484aa0da32aca8254c1aa60b93052d8256c1ae60cf306058242c17160e6b047982dc419aa0f5106b298956ac720e80a12adc344198a676106d585f0c64e57455858987ffc1c960b4b06b9837cc1cd60b5b066a8e4041aca0b930717830cc1dc224bb04a95de562fe20b130fff838541a2a091506579965413120d89078482d2c1be60b5b05c98354c12a65595843696d62cb2b0c01047682c4c18da0b1105668de5c131a17b105c18360c14820953054e82b84452d56959168825cc16e608f30579827cc542e0d7307b9833cc1de60df304b883aac1cd60d1b05cd83d6c1a560bab048d8352c1056095b055587facb62a5715068a82e4cec720bc33f4855c5672020b9306d19c34468555b15870a8cf1c8b323901078889b9ac62b0aa32c8a821f444ae0b2707938276c1bb60f8704339406413c559158fff960541f0e0847072395f9413b60ddb051d85eec1bf617fb07a382c9c1f4e0e3b04fd832a445a20b7304f983dcc1be60bab0ff58e38cbf4a2a170657825c41c2a70d1066256056180208ed1ecd85fd43fea0f27079e85ed41bb60a410433823d413c557e58fff83e1c108e0e4704ed8376c147617bb06fd85fec1e8e0b2707d3838ec13f6566506578385419525765190796fe4f5ca0d6505b283d94e1ca2f7d072587f8c1ae617c3050d8346c77923522bd72c5fc43ffe2a33066a87f8c1cd617c305e1835cc7792092b0575827ac14b62e33050e82e4c195a0bc9078c8c802e1cb17f106b282d945efa0f090ff1838c42f86088533b055d962fe238e306de827ac1bd60beb0bf5888ec1ae60f73067983bcc2fc60b8b0755839ac1eb60d2b056d8352c1056095b05559a19478c6459905ec82e4c77920b6506bc8e2ec1e6556658476832a4bf4a38e304f582fac44760d73067985f8c17160eab07358352c12b6686505c9830cc1dc608bd049e9cd62d0cb390107b28245460820b5105b8825141b095fa58600823b416261fff2dfc832fc1b6a0d7535ac9cd64483608bd04cc83b8c14820cb304c682c44131217d115e955696bd4a3d5b05d290464f54a097d17338344c7f8e0f8704ed82c9c67555ea585b38239c13b617db07c382f6c114e3266bd52c299ce4320966b552df2948a8a0e17051b835bc17f25ca4be52c2a3c8a895ca5bb6c9e8948a8a0e8904328207c143e0df705d4982941ce60fa527d08bb6ac14b0e1f0bd99821471c60ebd04f5837ac17d617eb06d28f91c1ae60f73067983bcc17e20df10755839ac1eb60bab06a58256c15560c312312820143ff20c2f04978cbb4fc4a0b25045295812fc4b45990502958141c2a0cd506628339478054625b34c89a1af44b17f12ea2915141d120865040f8287c838a09b3071a834d41ce60e1f30428e38c1d7a09eb06f582fac3fd60d7307b9833cc1be6090b0735834ac1a96082b04f98b2c445a20db50ffa83e1c1c8e09db051d83b6c164e09fb164b9ea8413b2092f0637824644b0e0e1506218335454a60e7904088937417b141c5bfa28387c2f6660851c7183af41bd60f7305d5836d46db61ff5051a824d41f0e0c4707238276c2fb60a3b076d82c9c1c4e09fb164b9ea8413b27f990637824641c2a4f9904318bb8afe8b097d05d290464ae8a09351b6d55d16808a0f8705238391c13b6083b051d82c9c12ce09fb1c5950d163fea17b51a83575161c4a0ca5069283c94a28a594522a2da514126a32c6aca2c25f41c3d6945b8a2887ec550d7145869a8cb1aa28b6c4537228981c1afe0e7310fd5b91618020e1f0637836bc1ce6411917e3823b41f0e0a4704ed820ec164e096706898866c12256c45859a824d4658e0e1f063790464808a0f8707238276c14760b2704fd9ea82808b0c01397c87fd42fea09db0bda833ec14820f2104ec5ee1611da0b130fff82df415fa0efd05298394c12ae0a77056787fbc1f3e17bf04ff83dfc17f23bc73e428303c8d0a628504d9839cc1bfe0ca5065496fe4157e56858416836d4f5f14685875e836d45cc61ff506a38376c108d5285958587faac50b082d3e8c50a161d626238be42c3694f1315c85873682cd414d94c85bc42822d4166e0b8f06b794212f10b608507d485f5c151e0d8f2842c91ec550d6085bb6c9dc1410ca0e370747825bca6f17705a58283cdcce0b0b6f2dcc8abdc166a27ed1a1352c16880a0e25065282c94114a750506008210411127fd8ba82c300411da760504b482da4131e3d1706478223c17522c87126985f6c110e5a81191382622ec0b7fd92b02c30041bee0c6f06d78f91c1752274705f8836c413a20a41076d830ec13b60a3b07c38329c44ae3506a202d20141eee0bcf050f94de2900b62f9070b828dc126e098f040f9afe412520b3505d4837dc17f25bf9117d93e62b7f375f904005afe610020bf91f23967e41bee0ca90416836d4f5f20eef3afcc3b345b1e2a17124588b44947159f986d282fc4ddf272f904ed8309c1b6a2f01069a9fc62ddf30f8704ed82c9c44ae6699069a8db6af5f30aad06ba839b465b60bf4b97cc3b6c164e339ab17cc2fe4180208ed35bc839a412d2081705eb87f5c1b6a50f9059a828d4126a22131a13543e6590e4ca11c0385f6c15f677793dbc905e2eef30c05046c836941dee7b7987668e69ab6f30d8d2b505ade6a6f20d91073b9b2e2a6f3247b34d058de6105a0db505068251c1a8e0b4704ed8376c2fb60ac705938211c178e285b0ffa5c5e613b60946a8bcc20b41b6a0a0ca0bcdf2e4acf20f1f1ec385f6c188e2af6ab3cd19e4149e69a0a33cc300411da0b13164385f6c13760afb044383b1c178e0ba734d0839a412d2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21a70493820ec14b2629d33f493282c53b76d9075e8e38c1bb209eb05f585fac5e16779906b9833cc1de60baf051783aac1cd60f5b06a58256c15564598b78eddb64678e23fb12fd8961ca50a38e2bd8edaa941d2d5b1d875e948e2d63b0ed50bea82a94dab20c01368e82b64c83a451cb68ec23b417d2241b054e8360ce6b1451d847682b6410f20d991ef1524761c6a7298b88ec5fdc13be0cb704278347c17be08ef054b82ea4854277a125a051876af3273ed3dd056876f70a093eb50ec24dc131e0b6f290ed729415dd621d868a8245417260f0907b08ee2a983b0c010588834448839641d85708a06a883b0a41206682622b03b0929059a828d4126a1fff056f82ea4684e3d810bed85eec13b60c271d5982d7c2fbe17f72dfc83d7ce7db082d055697212c7db1fff051f9569415fe6dedbb9a9abd41a9a686d049482cd41baa0835049a9cdb411da1fff194d85f6c10f66d99040796de4a0320f8704238391c13b60ddb051d83b6c1ef6080705938381c13f622573d50930b413b20dd9073783414195e0e153bb682164153a0be9118b838bc3f5e0d6527ea82a8cf5c9776d8600823b43ffe0a41062c85fa4117a4fd50fd75cdb63ffe0ebd1c71827ac1bd60beb0bf58ca6c1ae60f73067983bcc2fb60eab073583d6c19960d2b05d58352c1056095b0555821ecdb32080f06da87fd41f0e0e4704ed828ec1db60b2704fd9ea84985a09d90737832bc12320e15066a9d66417b24599131e5a1b6e85a0ebd1c71827ac1bd60beb0bf587fac7c8e0d7307b9833cc1de60df3048582e2c1d560e6b07ad834ac17560d4b04158256c155609f3197693cb418621fff06ba85fd41f0e084707238276c1bb60a3b076d822ec2f760f7b07a382c9c1c760a7b06bd8371c1b4e09fb2616832bcc15a08050717916643f5e0a051c2d8203c45a22c2b06788254417c60db53c068d8841cdd60ad86009ea8413b20d213e0c970329e5b1fff06f88203c45a20db50ffa83e1c108e0e4704ed8376c14760edb069d85eec1cf6080707a387f1c164e0fa705b38381c1b8e09fb2616832bc4b0e0c4306ba948b43f5e4599111d838bc17b217e304028f18c13b20c55048c839e2a45b0c013bfa87f441062098930fa82902985b1ff9164b5d0b6e51a0d3504ea87f54be9a0c010fff82c341aea68190407836d417ea0f8704238391c13b60ddb051d83b6c1a7617bb073d83dec100e0b0707a387f1c164e0fa705b383b9c14f60e0706a38371c15ce09fb065487fe4100a22570657838bcd99a0a4130fa826241e5a46cd0fe89dfd28d9b1fff0fd7824141aca52cd10f6839baa59b0e152b4a9d154f5ca0aa3316a5b3363ffe40cd04c4831b4159a0aa3269a839bcfd320e153bfa87ebc1aca7ae4a066c3cb42fa22c72afa6c7ffc18620a591f2387fe4100a0caf07179ba341aea0c01047682c4c3ffe0db52a8c82fd4101e0f8704238391c195209db06ed828ec1db608bb0bdd83dec100e0f47059382d9c1c760a7b06bd8381c1a8e0dc706d3827ec44ae758d3c06839bc1a0a5c0d076c95e3419920c6d0bd887f24131a0a410481820642fd20ec1054e87ebc1306569504a9970e4165a0a4304fe83432af1b0c01047682c4c18e2098904c0889cc67a60f4d066e89f9c153a0e1904c1881cc12a5758d8600823b4adea5c0d076c82704148217b104c487f441a920e49070c83d741a196e8d84008363414226dc114e090a645d223b7b197688b44fe81728da24689eccc91a0bb106ba9f0641db609db067d83e1c86e9648d86ba9a062891b08ed194d85f6c10f6097b05438361c168e0cc70473940641f0e08470723836d413b60ddb051d835d41db60d3b045d83dec100e1fc7059383e9c1c0e0dc706d3827ec44ae7aa1164b827641bb25c0d2906826241e5a760d07248ec041a1a23f3054e5d83611da0b133bfa8cf4c19ba0ca31f0983e4c1da633fca906c23b418da61f52b4c82b32b81b0c0104768348418e20c59063687f2475a1780d8600823b410e21fb105208262419c233d3079682f0411920cdd364c5dfd6180208ed0589997d467a6094d04c482cb418da61f504a982b3414820f63067182a741a0a0a190622597d611da0b1307918228c12a60a9d043683d8c159961f58636824441c520acd176883a541f2a0ee2ab7ac300410e21fb1052085f4413116af58fff832fc3ffe46753bba824d4e9ea617504078f91cc9e974f59f2393dd4c9eb0df105f89fdd41db60c3b04ed828ec1f0e0ca7112b90d12feeb0c011e4385f6c7d954f758fff98dd2eeeb1fff25ba824a4653617db043d9b664c6e94b758fff955d4f2ea6375adfc8203a86eb08ed112b87fd42fea09d905da8c95aaaeb1fff30ba8203cf2eb3e4706f882fc41ba246251a4399c62c2eb2cb107668392c1ae60b9b05098304c13460ba318e1519d63ffe0ebd1c71827ac1bd60beb0bf587fac7c8e0d7307b9833cc1de60df3048582e2c1d560e6b07ad834ac17560d4b04158256c155609f32d5a87ebc140a4db516e385f6c10f673b504948b2c4db6a080eb9dac7ffc876a6d992eda50ed63ffe6db52edad7ad4101d6db5a31282fc29b6b1fff049a87fe4100a0caf07178cbb4cd6a0e6f2f5a8203c1be20bf13f5ac36c485095eb5876688b44491627a715478b672cd6b17f1043183854f4715ab58fff9f2d43ff208050657838bc65da4598be5ac7ffc1b6a1ff507c38391c13b60a3b076d82c9c13f609d9164b9ea8465da09190657839bc1c2a459905ec9d662ee6b0c35071a83b542faa0bf92e9a83b6c187609db051d83e1c194e22571343574d63ffe453517cb534d611da0b1305718338c5b2d45358bf887ffc154a0ea5073787ebcc62a0ca927ea8e38c13d60deb05f587fac1ae60f730679837cc17160eab073583bac15b60d4b04ad827cc45a2223b076682f8c2fc6686505c98a2ec1a2a0d8d0621833541e660d65065682f241c623f5b101e53f563ffe5b792dfc832fc1b6a0d75280c83e1c108e09db06ed85eec1bf617fb07a387f1c164e0b6707738351c15ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a6306c882f9c146e7a7d0fdb5598e3ffe0da12331c379cf63a0c56ad31c7ffcb8c60c170beb82a3cf4fa0f4ea131c311c114e70a2ae31c7ffc88c60f17059b835bc9c72099ea231c7ffc90c60889371c821da90c708ed0fff90e8cbf460c893aec8295abf471fff36519c68c2fde080f051f9fa8c7c8e08a5059282fc41be21faf3f5a839ba87471fff3ad19fa8c1a2e6a1d0bf75d68e18021fff06529c68c18c20e61052b98de4132d71a38fff9db64d94617ef31f65fa8e3ffe76a3365193a8ef9460afebb51c30043ffe0c6105308398414ae53dd076b52a8e81b26b5d0bed821ecdb323becbe51c7ffcab4a0a3eb651dbc8c19be4a4306138389c13b617db076d82c9c188e70a3912b989f43fea0c3515f7831d47f956f23bb919487411dd7723b5219bd0c14e27643052c9790c1bc60ca505af832a492460a35049a9890c2fb60bdb057d8229cd2460ebd36219ea8414dd6923bb6c96072924776d9192d8b21c2fb6093b059d832ec11f60afb076382f1c104e08a705d38319ccf865bf9265083d7c105a0aad19138a69c712e0b6d15dd8309c144e09db06ed837ec14f60bfb05739afa4de3a0b2f144e969741daa17d5358e930746f2d67c3bb6c83af471c66c4304f582fac2fd61feb0537820b41ae60cf30779837cc154a090b05c583aac1cd60f5b06a58256c155609f32f5a88b441ebe17f13b6c930b4f5420b2f069a8275474fa715d3cae83db48b32611906138289c175e09db06ed82ab454f60e7b06fd83b9c14f60bfb06438351c134e0ae725a483c24ae9209c93eb45bd0ece860a3505d49050c2fed6743b4d09c4728e870c01047687ffc196a0ab505b783a7c1b3e0d1f352183c7c92860d5f264283af41bea082d062390c642fb66242a4a1c39cc91b23bbaa8a1c28d482856143871a9e9f282870935154d9890abc876ffd073982e94abb97643b3829090ce1b276d905fc9e894187d6a438bd99f1f294870b1306e682f34b9096243859a8d09a84870bf93b6c9e89415dd6c43bb6c9840cdffa0bbd1c7182f8c13d60deb05f585fac3fd60d7307b9833cc1de60df306058242c17160a2b07358382c1b960bab06a5820ac12b60aab04f98b2c48d0617d90bf89db6445a26e83161597a0c19aa665d048a9b5741e120a0505c48fa4cbeb20c90af41c3154cd056e8384009db641a620e31206059a0e7c4e2c2aa341c3854100217f13b6c8e38c1b7a0be304f5837ac17d617eb0ff5835cc1ee60cf30779837cc17e60acb073583dac1a560bab056d8352c1056095b0555827cc19aa4d030502823146c420b1904b8838c41ce20e81078482394189208e904da833029a0717f13b6c8e40416ca0d6505c98ef241e120bd9079982f241af16103840085fc4edb261fd0494828d4126a3d81043d85f6c17b657fd070a9bff471c60dbd27be827ac17d60d7306798322c17160e6b054d82e6c1a96095b066a9a5f415ca0f090718833c41ee20d4104685bff62ffe0d5f06ff985f2affb4bfd1c7185ffc1abe0dff154b82aba97fb76d904f5837ac17d61feb06b983dcc19e60df3048582e2c1c160d4b04f98922c45a20d3107188cdbc579d61fd840085fc4edb2457d1c71836f413d60beb0ff5835cc19e60df305c583d2c1cd60a9b05cd8352c12b609f316588922c1a620e31074083c24e1fa0cd527be82b94d2f970fdbb6c831541a2a0b45101182e4c1ea60812a7bec5fc4edb238e304f5837ac17d60d7307b9833cc17160e6b05cd82eac1a96095b066a8e40416ca0b93197183c228afb17ff06af837fc8cf9697dbb6c82e4c3f860da30409585f68cfa09351ec0821ec2fb60bdb045385f7c44ae627ca33eda6842fbd7a7d9e8d8d26c2fb60c4704538895c6c6d627d8600951f411d97c7d84d99a1f41bfe17ff06af9e1f2a8fb0afb06238229c56ad787d9d67824d441fd687d8476981f4163a5a1d04ef581f611da73bd044e82e946c2e4fbd85338259c13b6083b076d8291c17be0b3f04be8ff1ae77b75bd1a4d85f6c188e0c01047682e94ff0265dcbadec300411da0a351ec085eec13b60f873fc09f0f2e37b0c01047687ffc1cd20969050b87f5c131e0b4f04678273c2f9e7b3d075e91cf4e67a1fcf1c718213c13d60beb0ff5835cc19e60df3048582e2c1a9609f33b6c98cf4146a0e3506d283bdc596276d92f5a8293c1c9e0db51ca5835d41be9473d871298cf2f67b733d0fe785eccfc7a084eb99ec39cc174a693cb19eda4f413660d3507398b0043f9e0b6704ed8213c19f60cd9075e9f8f2d27b723d0fe785ecc109e763d371e9f8f6edb2770505275b8f61d7a29fb1a4d5d8f6edb209351a1385f6c15f60a4f3b8283af419b1723d8427825f4149e29fb37cc5f0f6180255dd0630829841cc253dd049a82a5c83ba2edb0bed82d1c198e08e704cb82c4cefba64dd17339dd7412a577dd85338259c13b6083b059383bec148e4374a5eec5f6c168e5178a9eec2a5c132e2a7b1ec385f6c114e368f2c6e8d94aabbb79dd32eecaf7cfeb20b5ebceecf604684e0c7b0bed828ec114e0e67190d50776174a097d1d9f8344c2fb60a6704b38389c11ce09db041d82c9c1df60a4704768925c126a1ff50bfa827641bb20cbd056e82a72c9bb0b1306e98274c121958dd847682c4cceba775d054e8208c176a0d5d04a983834e2f20b66bbaec2c4c19665b5cb3aec23b416ea093d054656d7611660e8cb5aec2aec1b7609db041d83b6c164e0efb112b9ea82dabb08010bf89db6416a20f51312a83c22f2bb0b67341c8276c145a3742b8aec3a1c170e2c4304ed828ec2f760d2707b682db4145a24cab32ec5fc4edb2621d066a5697617f217df3b6c85ecce23a0ca906528247c1dbe0c97045b8377c1ede0b5f274e82cbca33a5b1d26509187473be2bbb192d9ee84184e0a27069385f6c13b60ddb051d820b4712e2a7b118182ab415f63a9706fd829ec15ce0b872a2c8c68c1b320af506c197364131a1fd9260e82b5411f1519d9a4d85f6cbd3a0ebd1d4b57a7699420a59200c53a76de3a349b112585f6c15f6) (ReplayFast.packedGroup 5 0x17f4c1f525d52afe9d9f4c17ae0d3706db829dcd8a567d3b9e983a3c12de09ef0ff79414c1edd73d3847690b4cf3a60b1d078e82df416ae097707cf827fc17f2695304ef5e74ed3a60b4f26695a74ea3a60b8f05e79d34aa3a70c01326987ffca8a64ad33b698297cd5a576d384769ab4c113a0b43077f82fe4c8a56ad385fc9c34a95a70d57066b82fe4aca60a96a169c205c162e0b9704ab9f14a99a70bf922695d34e17f20ecf38de5934e18827552a269c7ffc10ae17b705df839fce1a7775305cb836dc129e0c9f074f87efc14fe6ca2bba9d954cf6a60e5f28298377af6a76b53058b9f14ad6a75353042f9414c1dbd5353a6a991d0ca0a6091f22a95754e1b1e094f2aa95354e1a6e6c52baa9d414c196d555385679094acaa70d8f21295154e11da7453044e9914ad2a77e5305898214c11ae0b77060f9594afca75a1d282982e5c1b6e09ef29295594ed4a65a5328298327ce4a55a5385449414ad4a70897079b9714ae4a70e7f2929c7ffc2f6e4c52a129d414c1f1d7c53a8298325ab8a7095f23a15b14ea0a608b6a629db28c177d7453a3a19bc8aa8a70d9f3c295914ed946505305ef5e14e3ffe0f7f067f82efcd1260adea829c23b416261fff344982d0c19860ac307618314c11ae0ad705bb823dc1b9e0c1f052f83bfc19fe0bf935219db64ad260929059a828d4126a0ba91a138383c2fb60bdb057d8311c104e0e671b0b99464194a5bf913c383afaad275a93073982e949f7a2c12ad49c5ffc167e4493248e8383c194a0ca93a4983af41b6a74e319ad5d24eedb25bf92b4283afa892740590bed82f1c66b568938fff9fc4c10ca0917071b9cc4c17dd7f138fff99c4c19ae0f77050f9cc4c11fd67138fff98c4c1aae0e77040f82dfce62729eb216c9558ac6271fff2e09826cc2f660f553c898385c1a2e093732b185fbaf227621333099844ca2260ba53e1e5444e1dae6ffcb089c2bdcc1c60a35176d85f6c1c4e08e7347183adacc270935061a9284c15ee6ed9176d5284ef87a0ed73e1e8ab3ac4271fff052b821dc9d455c13b4b182fe418021fff2bf183e041b420c61073082f9c182e0f17052b93f8c1b4a17e73ad182e941dad4fe384cb92f74c5c557e38fff9658c93c61fb7043b83d3c2fde099f34f19f28c3ffe76d9057f8e1ccdbda0ca5045282c94101e1faf2551839bad3c70e2538d15278e18026d63042883944111217d7059b83adcadc60a35163355b8eb5c62c01047385f6cc5c55ae3bb6c9538c1bc67705075e9738ac5c70afb06238229c86e95ce38416836d41c9a74e397c387fd2a9c70af7176d85f6c1c4e08e73471c25f4efba082d1c6d97212c1c70ba504768bb6c437a17db07138239c42420b6d04be8f7b42fea1ff5169e8299c13b20dd904ed832f415ba3a66b6b1d958ca28661432ecc5558e17b64262b2b1c28dc151e0d6f36515658e3ffe4662b4b1c3be4126a0d35061a87ffcacc6)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 36 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 36 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 36 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108)) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b108 : f 108 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 72, 76, 84, 99, 113, 123, 136, 155, 169, 193, 207, 208, 213, 216] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 36 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 84 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213 ||| 2 ^ 216).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h216 : (2 ^ 216 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h72, h76, h84, h99, h113, h123, h136, h155, h169, h193, h207, h208, h213, h216]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 216/2=108 by decide, show 216%2=0 by decide] at ek; simp [b108] at ek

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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, false, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b38 b42 b49 b56 b61 b68 b77 b84 b96 b103 b104 b106 b108


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
