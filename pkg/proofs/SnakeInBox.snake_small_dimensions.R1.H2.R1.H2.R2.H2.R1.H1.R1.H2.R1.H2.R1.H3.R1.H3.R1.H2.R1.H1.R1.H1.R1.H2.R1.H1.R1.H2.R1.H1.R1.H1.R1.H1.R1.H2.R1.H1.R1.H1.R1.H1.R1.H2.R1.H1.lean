import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(59,false,true),(41,false,true),(3,false,false),(54,true,true),(12,false,true),(31,true,true),(41,true,false),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(41,false,true),(3,false,false),(54,true,true),(12,false,true),(31,true,true),(41,true,false),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 1275125763)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12644987756547))) (.fork (leaf 39033266823171) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42333143932933)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 114908697059469) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))))) (.fork (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832447049751) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 1946378259) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550660251))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 34636696870935))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 88255274414891845003001860)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 95119232770189) (.fork (leaf 103915460059277) (leaf 129361999467265690067828876))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 1433647) (leaf 105015105904783)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 134702322458773) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 1499191)) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802505322663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 47834057990151)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 48933703852041))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 61028197556295) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 134705007206611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 134705007206549)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 135804116164759) (leaf 135804653068439))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 136904298930391) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 1826911) (leaf 52232641437727)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212113) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 16309379299))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627415068771)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 70926084202601) (.fork (leaf 70926084186193) (leaf 70926084153425))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227349))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4260175) (leaf 4292943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4325753) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4440461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4489711) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97)))))) (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 738238467)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9329238147) (leaf 11545476112387))) (.fork (leaf 37934023614467) (.fork (leaf 78582687194285503361908741) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 21441080778755) (leaf 21442020302851))) (.fork (leaf 109411004637315) (.fork (leaf 117877573070759544562450567) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869320014209028) (leaf 14844413698051))) (.fork (leaf 94018647187587) (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96217938911367) (leaf 117110136283269)) (.fork (leaf 30238650327047) (.fork (leaf 84023517546408279781031942) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118209782145159) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 18143619768329))))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 48932092846101)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 10537361555))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 105014032031887)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 24741763391493) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 30239724216359) (.fork (leaf 56628540203047) (leaf 88858040197222780681601030))))) (.fork (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811120682653817520134) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 89464347826477860678582308) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 62126769446953) (leaf 33538661834773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987412501)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 100617327796375))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 66524816023607) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 138001260109979)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362575921) (leaf 4362477601))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 47833655336967) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 127008023044231) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 57730333745221) (leaf 57730333745161))) (.fork (leaf 128106595147973) (.fork (leaf 137826103698205960868233352) (leaf 51132727140421))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 114912724033677)) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 52232104534087) (leaf 134705007206597))) (.fork (leaf 121510330671253) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 144476007398866557538517150) (leaf 141302345490653)))))) (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 123709890961617)) (.fork (leaf 141302345474257) (.fork (leaf 141302345441489) (leaf 6913024067)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 64328745918563) (leaf 128108474425509))) (.fork (leaf 130307497681093) (.fork (leaf 1892455) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 66528037642281))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 139104127590605) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129722499121) (.fork (leaf 67627817787491) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676543674628493180980))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204310323415) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 66528440393833) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 8389615675) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16846119099) (.fork (leaf 68727732084797) (leaf 141304224768221)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 141304358985975))) (.fork (leaf 141304358985967) (.fork (leaf 154751987681179281534091488) (leaf 4227333)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4260103)) (.fork (leaf 4260105) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210967) (leaf 4342041))) (.fork (leaf 4210975) (.fork (leaf 4227361) (leaf 4325665))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4276531) (.fork (leaf 4211007) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4211023) (.fork (leaf 4211039) (leaf 4276581)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4424077) (leaf 4424093))) (.fork (leaf 4440485) (.fork (leaf 4456871) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4456895) (leaf 4473287))) (.fork (leaf 4473299) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4456943))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4424193)) (.fork (leaf 10200743947) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 548875))) (.fork (leaf 14362001419) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 548883) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 117657945423896) (leaf 136349643374616)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 98967723868206) (.fork (leaf 12550783022) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 117659824472116)) (.fork (leaf 12080472116) (.fork (leaf 136351522422836) (leaf 112162400469046)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 136351656640566) (leaf 14362828886))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353133035596))) (.fork (leaf 14698594390) (.fork (leaf 136353804124246) (leaf 1794155)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1f4c0f4d03a686d302d36034c1d4d06a602a6e094c014d0f268393019361a4c0a4d01260e26f062602268213400983f1b07c603c686e302e3701c60ec6836340b18131b00c60f4683a301a37c3518151a028d0e460646c0918111a008c1f0dc1e180e1a1b0d05860186c3a181a1a050c090de010c1e0d07068183068360a0c020d0e060606e040c080d000687fd03fd607f41bf505fa01fafc3be81bea05f50cfa04fac03e83dea0ef406f5c35e815ea02f50e7a067ac09e811ea00f41f75e0f7407750dba82dd00dd61d740d7502ba04bae01741e75073a819d069d60a7402750e3a063af811d021d400ea1fb40fb581ed06ed41768076b876d036d40b6a19b409b5806d07ad41d680d6bc3568156a02b50e5a065ac0968116a00b41f35c1e680e6a1b340b3580cd074d41a680a6bf824d004d43c6a0e340635868d028d40468386b830d010d4106a00341fd583f501f5437a817abc07a83baa0dd502ea0ceac13a803aa1ed40ed5c0da835aa0ad5016a0e6ac19a809aa08d400d5f0faa07aa81d5436a816ab01aa0eaa83550155704aa00aa879541ca80cab0d2a052a80950715783150115410aa00541f9583e501e543728172b80e5076541b280b2b04ca00ca87a503a57e06941a95054a80a5072560c940495044a004ae1f140f15038a86c502c5603141d15068a028af048a008a878541c280c2b0d0a050a808507057060a020a8205400283fcb07f203f286f902f97c07c83bca0de502f20cf2c13c803ca1ee40ee5c0dc835ca0ae501720e72c19c809ca08e400e5e1f640f6503b286d902d9603641d6506b202b2e096401650f320732c0cc834ca0a640265fe1c640c6502328219001961fa40fa503d20dd2e0ba403a50ed283690169609a401a50f520752f03520d5282a940548394b065202528229002970f92079281c943648164b01920e92834901497c1248024a1e2507120312c3448144a02241c25c1848084a082500120fe2c1f880f8a1bc40bc5e03c41dc506e281710671609c401c50f620762e06c41ac505620162c3988198a04c408c5f803107d141e8a07441b4582d100d143a881a8b815102514028a1e440e458191069141488048bc3888188a044504220022c3f081f0a07841b85c1708070a1d8506c202c2c1308030a1e840e85f03420d4282a140508390b064202428221002170f82078281c143608160b01820e828341014178241004143c0a0e0406058681028140408380b8301010141008000b0ffc07fc81fe06fe7f05fc01fc877e41bf00bf30cfc04fc807e07be7077c037c86be415f005f30e7c067c813e023e7803e07de41ef207781b7982de00de43af01af3815e025e402f21e780e79819e069e414f004f3e1c780c79023c821e001e61fb80fb903dc0ddce0bb803b90edc836e016e619b809b900dc0f5cf075c035c86ae4157005730e5c065c812e022e7005c0f9c83ce01ce61b380b39019c0e9cfc1a700a720939009c0f1cc1c700c721a380a39c047038720c39021c041cc00703fb20fd807d9e1bd80bd901ec87760376605d819d904ec00ece1ed80ed9036c86b602b6602d81cd9066c026cf8236003643eb20f58075986d602d6406b03ab383560156412b201581e5983960196434b014b3c04b038b20c59022c042cc00b03f320f980799c3730173203981d9983660166413300333fe1e980e99034c86a602a6602981c99064c024ce089800990f8c83c601c661b180b19018c0e8cf068c028c8246402303c33070c030c868602867010c0e0c8306408301033000c0ff483fa01fa7c37d017d203e90ef406f4c0bd033d209e801e9c3dd01dd206e90d740574c05d039d20ce804e9e08e800e90fb483da01da61b680b6901b40eb4e0d68056904b4805a079a60e6806690d340534fc04d038d20c6902340434c00d03f520fa807a9c3750175203a90ed406d4c0b50335209a801a9e1ea80ea9035486aa02aa602a81ca906540254e08a800a90f9483ca01ca61b280b2901940e94f834a014a4125201281e29838a018a434501453808a070a4185204280829800a07f241f900f93c3790179203c90ee406e4c0b90339209c801c9c3d901d9206c81ac982b200b2439901993f81320232401921f480f4981d206d24169006938752035240a92094801498792039240c903493c149004921c4906240224c109000921f880f89c0f1037120b8901c40ec4c1b100b1209880189f0f44074481a243510151301440e448322012270444004487c241e100e130d84058480c207427834201424121201081e0983820182434101413808207024181008130404000487fc03fc7e07f01bf105f880fc077c60df005f10cf804f8e01f01ef1077881bc06bc60af002f10e780678f02780478803c43ee01ee303b80db882dc00dc70eb806b8815c412e002e30f380738819c069c7c14e004e21c7106380238c10e000e21fb00fb1c0f6037620bb101d80ed8c1b600b6219b009b1e01b01eb1075881ac06ac60ab002b10e580658e04b008b100580f98c1e600e621b300b31fe03301d310698814c024c601301e3107180318e1a300a310118870c030c60430083100180fe8f07e803e886f4417a007a30ee806e881740674704e800e887b441da00da30d68056880b407347c19a009a208d100680fa8c1ea00ea21b500b51c06a03aa20d5102a804a8c02a03ca20e500651e1a500a5101288714031460450085100280fc8e0f9007910dc805c8c07203b220d900591f8264006443d220e90069186a402a4405203923832401244112200901f1183c401c4436201623c06203a220d1102880488c02203c220e100611c3420142202110e080608c0820102200101fe1f07f003f086f8417c007c30ef006f081780678704f000f087b841dc00dc30d70057080b80738783380138411c200e01f6183d801d8436c016c380d8075841ac00ac304b000b0879803987f03300d308298404c038c3063002308218001870fd007d081e843740174301d00ed08368016878268006843d420ea006a186a802a8405403943832801284114200a01f2183c801c8436401643e03201d21069081480248601201e2107100310e1a200a2101108708030860420082100100fe0f07e003e086f04178007830ee006e081700670704e000e087b003b0606c01ac105600160fc3980198204c104600060c3e801e8207401b41c168006821d4106a002a0c128002821e400e41e06401a4105208090071060c40044104200020e1f800f8103c086e002e0603801d8106c002c0f8260006043d020e80068186a002a0405003903832001204110200801f0183c001c0436001603c06003a020d0102800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7b074d85e6c10b617670b938ae841ace2b8892a4c29742efa0b9894a4c20041d020b99057983bcc149536498479827cc2fe60cf306f987fcc1dd60d1b04758d9c46dc138498be183b7250930ef305e54c1263f420e809024c23cc19e60c0a97c4c29742f260da30bd18321257133731042e4ce261d0208f304f9833cc1be60d0b05458fa42531317930479827cc19e60df30fe582a2c1a362f111b3889c2245130ab1065887fba59131f2107404d2261cba0d6d062e821746e622089878182a0c3e792f09857187cf26e1308e311b849c26162a0b2513e04ac2610020a5d064c89b041dba243107404942616860edc9c84c2974180638f09884c7fc41ad6176b0679837cc1a160a8b10044a8263fe608ea9904c5e4c1ad6176b0679837cc1dd60d1b0611886447f81200987848ffc65e2208b107784dfc6157a1f7d076e4efc614ba0a03040183b7247e30a230f974f7c611c608b296f8c30041cba17690fb482b6253e3305104454c7c614620de105e44fbc61cba1f9307098344c75e317d30f9e8239c2f360ea69e78c3a742f392cf184038f5c416260b849c78c380c1db928f18bcd8239a61e31f9315d0831742f360d271ed083a6c11c617670be948dc61c2617d29eb8c376c100e097106c2495c63f261f89069482a74132217d3040e838426ce3179306398d30274e30bd9074d821ea64e336d10be9489c611620f089e38c7e241a760d9b0bad8324270e31f9906dc4a1c61ada3bb09838c32d41d0120718fc4822442f212fb18baf87eb4776127b184088283277632081047a8cec62f360a4691d8c221c1d0e0987074d8216c14b6093b076d8229c5a013eb18fc9824ec3e760e9b052d8221c1a4e0ae7052a82174194a24b1844e85f4a716308c307514a2c63f260ca5060285f4c1c2609929b98c7e4c17260d9306998ccc6136617d29198c7d241e113d318511832ba5a630c6d1a98c5fc4482220809c98c33cc3e952931860082a6c12763e3185a0837843f113631852a85d942fa53a31850e85f4a5463089106b287e24114a0a549618cc1441d4534318fa28868248630be9066c4e0c63fda1f889418c87841d4530318bec8e44413061f3c97e8c216c3e4d37d1860085d9c11ce0e9b0bcd8236c17361f911ae8c5f84168125d1864187cf273a3085d064e87e2263a31f890be98fb463e760a5b05734db461d3617669368cab441d453ad187198254a55a33d9104f54cb463fe20e1b078d833cc3fe61fcb04c58c34251a30d25058a4c3461e120c65058a4fd466ea2179297a8c33cc6ea30e1b13e049d463faa0bed17284ad46162a0bf3051548d4610023dc107404b5461b360e5a9aa8c2a6c17360e9b0bcd8349c11ce2f809f28c3bcc18352e5186668fe441b8e2e811c204a9463ffe17970bc68355a78a30e8d06a18d1462eea3ee107514e1461de60caa9428c2d942e513051867983baa40a32f1104f84fe4657420ccd1bc8c5e6c2f8d279186798342a77231f89052a8de8412752391877a830327b230ef30465828e26b231ff1063283b941e120d490719486463e8609529f48cbc441de12e91841482c526d230e810b9883c2275230a5d0bc185e4a65230e8104588f24611a20f089648c7fcc1e353491840887e2249230dc107404e246100208d1074085f542e420d749788c7fc4195208a907844ec46106609529588c20042f420c6107404f44616820ea106dc4d44619e608f307404e4461cba17d9077e82b6242230edd0679835aa5c231f9305918af024c230cc304594e8461db63761042d8207478231f27062e4b0462f360b3b0fc4490462f360c3a9c08c7e4c12761f3b074d8296c110e0d2705738295418ba085d040e891827bc30b291c3082954103a0987062e8296c114d21e185ba8fb861bd60df305954db861dba0d4307514eb865d021f889570c7e4c16760a870b938239c57421f89042e82ca4153a0a551fb0c7ccc2fa52f619b30829526ec31f93046d83b6c1d36085b049d85d9c3e4e1f890be982a7410b9296185ba823643e561ff304a54b9862f360ada9b30c23942fa526618600839743eaa0cd5046f8307418ba3bc10506491862f6617d29c30c7e4c153a0b290be9829542ece37a1874d8221a4f43179b0b934ee86153a17d295d0c5c9c11ce2801062e4f6861cba0ea704b387cf413260cfd05c94c6863ee634a090d0c30041cba1769068b828dc1a9e0bcf0bbc8820415b2179b053d4d28618020e5d062e8349c164e1727074d8366c2f360ca705e38259c17260993067e87cf43eaa0ad505a64e4863fe20b15041487dc242430b1315108264a5c430e63077182ef42fd209369510c397414ce0d67074d8216c194e0e7b0f9e89e041cb20bd89010c275417e93fc18bc98308c69820ea293e0c308c12a53bc19d6087d1a5783093307614cf061b360bc691e0c7f4c2fa53dc1852e85e4c2f0630c092e0c29742f26178316a04c7061cba17bd063e82e4a5d830c2315604db0619ca17289360c226411b13ac186cd82c9a55830a5d0bc985e0c4982358104a94d30614e609529260c29742f26178311204c30614ba17930479827cc2fe60cf306f987fcc1dd60d1b04758e9025a830a5d0bc98222c1516098b0679837cc3fe60eeb0bb583c6c74830c2304a98d60444831fc3076e4f1063fe21fff06cf83c2248832781076c4e106135217a90fc44c1064f020b929020c7fc46702179297c0ca00410b93781867187cf24f030e5d07418220c3e793381872983c2247031ff10bc98342412a5358185398250c1d45398185f885fc410e22181841882d027d030ef304f54ba061d36093a9b40c3b741d0208eb0ff985fca65030c01072e825641dfa0b41041085f6271030d4306fa4a20615920c5c9840c320c17b1208184738a00466012f01860082e6c18760b410fd882fc266030adb059d85c9c5a031f910bc88217418ba0d2904e487e2242030925062282c525c031fd105a04d80610f60e7b074d8216c12760a3b0fc482ec417e13401852c82d0248031f89058882d0250031f9306b985dcc2fa5) (ReplayFast.packedGroup 6 0x30e5852e85e4c74ca17e304a983b742e862c3106b54cd961802087119d24f5967b4a0b4096b2c5ecc1d39356591e08254a4acb08310bf84e5961cba0a9b062d83a6c14b60a6706d3882241b253a6585f18378c454932658bc68820244cb0967169283c0c1b253465860085d9c11ce0ae7074d85e6c14b61fdb05cd87cec2fe20bf119d2c2d042f623da586e887e225b4b0c0105338359c16ce0e9b042d8296c15360ca7073d838ec168224f9041085fc2454b17930559829741dba1fe31f2882daa514b0a9b05cd83a6c2f361fdb059d89c962fe20bf10be88cc962f621f889192c5e347a4b179b19804b4961cba0ea704b387cf41b261fbd04c9484963e7a3e25874d8329a5c4b0bed0fea831741a4e0b27074d8366c1a8e1f4711c84d09613420b409212c29742f860edd06b585dac19e60df307758346c748a0ea295e2c208c4a8933c5872e829ec1d4e0967156289e043e7a0d1306c94c716150a0b3690e2c3b8c186209930bf882d9c14b60e3a9562c397449f2278104be82e4a598b0ee304c9884841ace28c587418246410b62f449fa2c291411092f45873d85f626e8b096713a2c9e842f393b4584f28379476b1334587518d1441bd60e6106f98282a4a8b174304a94e5161a36095294a2c7e941e1131458479827cc7c8b0cf306f983bac45920ea29d22c5e4c3e862c689922c22d41db9224585ea8c1c2788b176b1622c37cc1a362c689222ce124708b080106a18275414ea0b0d059082fd43e820e809dc2c3a8c44d20eea99c2c7fc43f4a17a5078487f644b0b09e1049c4e6163fe21fff0ba4837b2430b3301120882fc25d0b092b1a8282caa4d0b08f304f985fcc19e60df30ff983bac1a3608eb1ffc4e2162f2617431842c5f0c10463b049f82c3a8c1dd63705867989c161ad638489d82c841412a52b05852e85dd46fe20b749e82c3b74178609529a82c33cc1be60d6b070d837ac7ff12105852e8386c1a360cf306f983bac2ed636e09902c397416460a9d06948b86410723fe89c02c39743f261fa3063187d327ff30a5d0bc98208c2f8609531ac083b7267f30e99076e48fe62fda17d29efcc39747df21f929afcc299c6df23ae09cfcc39643e7929f9860082e6c187626a89f7cc7e8c10c609929b7cc259c16ce179b052d85c9c1c76085d049482fc269f327b904a9493e64f0217d89c7cc3c4c132528f99e1482fc261f328810bf8483e61326179b04b34bde61cba0e3d049e83a3c3ee6176d198085e6c17360c3b05f885fc44b522279046d83b6c1d36085b049d87c9c50521f88993cc5db44341227984648a66278f31f93046d83b6c1d36085b049d85d9c1d0e3c190fc44bee61d3608db12d449ee62e860ea29ddccd4c417e20cc912d48f6e63f260edb1bb08216c3e663c1094dcc2a6c1276240090dcc30041cba08db056d83a6c2f360a9b0653829ec17b217d9050c830643e7a095905a04c2e610022b111788839d41baa084d074082ac4179a0ef105228204a5a730c3116984d4e642220eea929cc20043fe20d39051c835843fb13e398771823325c730d9b04cd4d8e618ba23c9042e4e8e63f2617d30472829545fb20b270f938366c10b60907076d836941d921f9097ecc317410ba0dc9054e8bb6257b30ca507024cf66103a0c5d069387c9c1d36085b049d83b6c2f221f9104488d2425db33f590fc44db662f360a7b16f84eb662ece0ae7074d8296c11b60d270f9d8b40249b31f9306b28384c743130d987518350c70913f59849d836941d360e0693acc7eb416bd3b59984c82f5a56b3087b16f84cd6618020e5d0faa823545f613559869387c9c1d36085b049d83b6c4f513e598fea82fb4181936598ff883b9410ca0e651a2c4c966134a3918912cc2b6c74d208110fc84d16611f20f09066882fe250b30a190f9e4c16610021ff106288394417f1379986368d4c4410217d10bcd830ec17e20bb110cc87e247da2280094ccc2b245d521f9090ccc5f4466323c710bc84da66180217d905ec87f04680132998ff887f245d213c9991f48336c74220d9b060e8204472d13099840087fc418a20a5106784dc6617860edc938cc7e4c2ece0be719744cc661db63761042d85fb47821351986e0827c24a330a25058a4e466143a08b2948cc7fc411160dcb136483c225c331f9305438239c743322e9052a4a86613f60a07067c82e12783317d30672829526833088704c383a6c14b6093b04538e7427fd31fb906dc827f4124527e99c0887e243eca3de11d1448fa65bd20c009ef4c230c4da12de98bc887e441e2235d09cf4cfaa41c3529e9867983bcc3f9617cb04b282c526dd30e5d053d83a9c60612ae9878882d0265d31fb30be948ba61d4a17d29e74c3bac1d452ce984738e8c4574124e9854d82e6c1d36179b04438ae845ed30dc9052a4dda619e60df305f98386c1bd60a1b075182a4c19260ab31d884e5a611760bc894b4c232c7d020ea290b4c7e4c1b9209a5125885e724cd30dd105a04e9a615b60b3b10384c9a611221f889134c33cc1c362c6984118254a68d31767047382b9c1d36179b052d8236c17361f3b13d4c30042f221f910788822447c613da9851182e3a5b530bf10bf8896a6180217910fc8832842f820b409f54c33cc1d952ea9876d8bf4418b926a985f88eaa62fe20db110c04caa618020bf10bf8836c45c0134a98be985fb42f3938a98f92820e251530a5d047985fcc19e61ff3049583bac11d60a75075182af41db93d298fcc82ee25a530c590f9e4d4a616620a29074283c6410f13129957085e6c18760bf10494838a47453085d052a8c8a6114e0a5b04c34f0a61c520a549614c397415ea30290bde87cf250530929042e4c0a61cba08f5057e82bd25f9317f112088ae824f930d9b063d4ef2610020a6118244cf265412390891e4c9e046e613dc98461824e25b93084705238391c1d36179b042d8329c2ece172706b38d2224d931f310fd28221255931f43051c4cb261be622c9868d8d9c2799308cf06c1830041cba17690fb48233c1bb20d6d17a4c21ec14f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae7074d85e6c14b61fdb0f9d8c8f64fba17f0911ecbdd410e2278116d28364a487b093b059d8a0f61d36179b1fee480f66e2a17f09feec21ec14ce0ea7171a49f7653f22f149deec35946a1a0a5505f889044150d2ddd9e9a8d37417e125dd852e82a2c1be6176b1b8c487763f260abb075d83a6c1b360887069387d9c14aa3f610bce4b3761d360a669a6ec2ec4582233c49c6ec2d0c2fd20a251368483761cf23b5d11d687dcc4ebb325d12124ed763ee6325d044985de4484a0e1512128f4d418e60a73040a8d9c42fe20e1b0618833cc5fea17eb06b14c97614ba095d045e85d644d5a266d1a768d5b46d3a2f9d04ea8cfb25f3b3bed05c687edc1a860ea306f5837cc16560a75052283914166e09370bbc87cd418ee2e9d85898b3126d3b37ed05c685de43f6e0d4304ea83a8c1dd609eb06f5833cc1de60df306e58206c19d60b0b05958ed1414ea1f35063b8224c636a0b3b0b9385e9c11ce0de70fc9888742fda17d306598b8843fc6212118e2488763f260b230bce83274113a1f890be9826943ec608b3061c8270a6fdb177111f68efb667da0d4319a24cfb6171a1fb691f6c29741daa0dbd055e83af413aa0ea30fdb82fb413d60ef304e585fe4126e0ee3061885fc4199a2ced99e0820ea69db0c73053982f94102a0e151b38890b41c36091b0bb8833cc1de60c0b049582f2c4ada356d8bc682eda4adb296d073085dd252db0a5d075e8bfd4438a3b2d04f18c7124cdb262d0bcd8a9b614f60ea71136c259c78db1779171a4b1b618020e5d05cd829ec148e0ea70f9e8c0a419060cf506da85ff416820a2106ec48eb61c2a242c9ed6c23c4142a0af09ad6c342c16160f0b0679837cc17e60d6b06f585cac586926ad844682a34176e0c01072e8fcb42f360b9b052383a9c3e7a0c831f168c0a27e5b177919324bcb6539a1f929b96c5de4516a2c8c9d96c3974186221c50bf88344c52e92d2d872e8d334525a24f5057a4a4b6180230291a668f8b61c6a0cf51b16c36d41681262d8fc982cec2e4e08e715d0821742fda1fed10e6490b61a2a3671070d89e4476b1202d8bcd8ff361d4e09671b664df363e7a27cd8fc98329c1d4e0e9b0bcd8349c167608e715d082174539b0c1d040e8873677421f889f66c7d0c12712ecd854c83a026d9b0e5d1a668899417260cf5057a837f41cfa1f3c9a66c82241cb924cd840082e8410c20e809866cc2d42e8631449fa6c39743f260d1307098ed363e7a17630be94cd363fe21f1f05db85e5c1e11354d8600839741cb20a5918a6c84543e79214d872e8386412323a0c9b26c7e4c3f12093b069d83a6c1b360d270713821741c5a09b3074e4a1361c52308d0fc4481363fe20eeb04f5833cc1de6088b05c588cc2671b3885075148e3673020c009ec6c200414ba179304aa83554123e17df05af829d412560b2b1bb485caa751b210d052a4aa363e720a549946c288c155d228d853a8f23613aa38489646c2e3455c221851a988e8447429308d97dc824ea411b178d19328d4c4430a179b05cd830ec4b523bb9046d8c4a475c1350d85d8835947721390d8ba1838ca521b092913a28a7e2421b2d650fc94f8362f2609530be1884124c1b2b5105f54e8365b6a1f3c9506c39742f7a0a7d0bec4f03610020a5d0bc9839a416d20a4f0fc7837e473d2095297fac5ddc126e30591cf488e0257eb1f9306e4826946662179c96fac36343f2135f584358d41418d539f5851182eba53eb087d05c94c7d618020b8d074885cd413020c90937acef542fa53af586d985f4a55eb0a1105e44cbd62ece3465074d821c469eb1fdb05f8493d6146a1f3c9c7ac3164610128f58bc98247c2fbe0a3f16344bdd6194e0ea706d383a6c2f360a5b0fed82cec18b621e49abace9c4194d257587428a12412352975909287f6a62eb17350666485d66c920a5c9f3ac300416822da5115a499d63fe2088b05d583c24163a17cc9e3ac7e9415092c75854d8f254133524758bb18c70411652875854d8316c1d360a5b043d8299c716927b58be98238c12092bb58400829741bd209e91b404b6d618021f9b073d82d0412b20bd898dac5e6c436b0a7b07538fcd25d6b0a551b5ac221c150e0e9b0bcd8329c416922b5854d8316c1d360a5b043d8e2d61b4e2e34945ac5f44466930b5979a85e4a416b0a7b1f9ac259c5c692f359622827ca6e6b0d9306b38216c1cf60bd8999ac32841d2123358bf88f4d63fb60a3b071d83a6c10b60a5b0653839ec16ce2e35872e89e04558a0d9305ec82ff43e7922358bb182a0c17252c35958283a8a686b0ae91ef4490d61d460bf51c28827aa606b0adb0fbd82a1c1d2208b9075c8295277ab1fd315eacc2142f2533d584c18974247ab1f930b938239c7742179c92eac7f6c1a4e0a670bf885e74129a0992976ac33241b922fc8936ac7e4c69aa3595122a8264c1a6636d911ca4d3561e2a23150fc9828a412522755059987ccc6e8a099293aac2c8c6caa179b061d8259c2fe2099304a685e741a4e0e9b047d87e9c7cab271906dc8348a6cab1f93059182bec10ce08e70bf3836e42fa63455869187eca48ab27950bcd830ec17e20e290494829546452179c93cac2a1c2e4e0a55059485e72472b1f9305438239c7831359584b382d9c2f360a5b0543838ec51f13e958fc985f4c2ece3c950fb34ea56171a0c5c954ac3274165a0a4d0bce4f2561d360d9b06938389c79e138958bf882fc410620b4106d88bc562fa21f889b8accaa417a21f889d8aca3945e012b15840c87c941c09231585f8828ec10b60e7b16f8494562ece0e9b15ac4a45617621fb11eb2484561a320b409f0ac300410420dd116088dba2742b179b05cd896a2642b0c010750836c43f120ac906648bf942f360a7b07538ff964f020bd897f2c7e4c150e172704738295448c2179c91f2c236c43722de5874d8329c4f0125e58400829842eea0bc1066c487962fe2336505f84bb9611060d929b72c30043f120b7106e882f6c5c720b409e72c300459cb0ca106d887e2411920e909472c2ec47b49) (ReplayFast.packedGroup 6 0x3bcb1e55cb12c1e1d2cab852e85e4c144617c3041183b742ed60df305a58346c3fb221729d95c8cac56570f0f06628b12a46571ff1052e85e4c779621cb06798342c3f960e2b077583a8c2f860823076e85dac11d60df30ff982a2c1a3617f317888254c562209f10778828cc6532389107844ef2e47962bcb985a8250c628923cb95888972a7b9717f30ff9823ac709125cb840085dd4448a0b7498e5c5db47a6921cb9382829727d97354b1de4827546e9526cb852e823cc2fe60cf30ff9822ac11d63c4a9a65c200414ba177505ba827541baa218a9fa5cc5142e862b4a9ba5c29744f662db3076e4ad2e2f2609f310ba837cc178639449aa5c29742eea0a751de487df442e9214b873c82974671a0eeb04f5833cc1de60d6b06558f12e2f862bfc9625c30042eda244b921e8f4d450ea304b945a82fc475521f8897c5c21b44f0232b293c5c29742f26092b0595833cc1be60d6b070d837ac1d460d430ba18f41243170cb51f45c22d46d012e8b872e824ec16760e9b0bcd821ec1d4e2781127c82f6414322d289c45c20043f1208910fb28c8141d221729070882cc42e8233889985ca2d4664a0bf09e85c30045be608e5052a82a943f120891190285ca41d2235bd0f9c8f442741723d50fc44a82e10021ff10fff82c041e02096106b082d842ec20b090ff38385c192e0997072b8355c3eae0ed7073c8dbca7be727811d594b7ce3f2617d3170c83a943eca25fd0fc4487ce113a08e5050987eca6de70c691a79820546ce20e1b067987d2c3e4609389a79c21b4118a27729c79c372c17960cf3077983bac16d6091b1ffc49dce3ee6177910da85e6c4102387305a1899ca6ae70e5d16368260c1afa0af498b9c3ac41de1217384a982c947d9a1f4314b4499ce171a2a51042b8808413aa08ab121a833cc1c3636709c39c2974171a085715ea85d0c7e092fb396e4880b4660127b3852e87df411fa296099d9cbcb410b923b3875182d0c49812db38400835ac11d60cf30ff98392c125617f3046c82dd44bca2c889d59c364c59660b929959c364c51660b929e59c230c1be92cb3872e87e4c142609131da64a2ce1cba1f93067187d8c3e7a0c130be949cce3ec626109d99c39741d4e096706c982e4c122637809a99c20043fe20a5d176982a041cd2096906b482da4142e1fd7049787d74199e08c3051c87d2c119621b5067983bcc2f36088b04d582eac10362919041585c9c11ce0f09040985e7442d232990426834741d9e0cad06e64bb4e10021ff11d298ae4c19020c510528839442eee0af7050082404126e1fb7046188d4c436a179b0b938239c57ea0a231b3148d4e1d4620dd04f5832b41de60c7704e58284c113a30590bce8398c41f217269d29c20043fe20f0106b082d842eae0ad7042b8230c12721f4b0465833cc1de60d6b04f58efc41d452b9384008297456260d5505aa85d541b860a230457886d42f360adb05bd82bec2e4e08e70748820e42f3a2169048882ee41a3a0cdf0fcc83c34195a0def075583ac41be61fab04e64ac4e14ba17931d488804c1b460ba310da85e6c2e4e08e70bce885a41a3a0d7f065687cd41d9a0bab0bd5833cc1de60d0b05798322c56223ff110204804e3fe226e316f18efc44b822f1107848cb4418ca260d17604b78e3fe20d6b0bb5833cc1be61fcb05458bc4461a12ee386a5835ac5f8526e38fc98a1d4436a179b056d82dec15f61727047383a441072179d15fa885a412220bb31b318958c1d5e09af186687cd411860cad1c514958e18020f1105dc82d041e321f990ba088e8a6cc717930ffe8efc41b260d6b0bb58299c1ace0cf306f983a6c10b61f4b05a58346c194e0e7b0fec8254c49f20ae9156448e8e14ba2ea306df832b43e6a17c311fe83b7451520b431c514ba8e100208c3186683a8c56220e81077588a24196a0cf304058228271472b1114184a28e72863f430f8f832fc3e9e0bb70bcb82d7c1d7e0e79106182234171a0b3f186189f0c5d6a1ff1052e83094114a0d6f046183a8c1dd60beb067982fcc11160d4b06b5828ac5e220f09058a831945f871fd91c6e8e1224f870c010ffe8dad414aa0ec9143a886d42f361f5b056d85c9c11ce0e9115fa8364c14ce0d67074d8216c194e0e7b127c82f6415420b41064883464737930c384728ca32418731b510404fd0e2f1a374297a1c288c4a71374396e48ff342f360a87049385c9c5742085d06e4822747519394394c1822343f26178d05c687c7c197e1f4f059f82d7c1d7e2f830ffe8dad450ea21b51ec185e6c172608e71fc1c7d8c2fa52f838fc9886d42f3608e70be987f4c690523838bc685d7a7b070a6706b383a6c10b60ca71ffe4a60e4cfa179b05cd827ec140e0ea704b389c0c55070c01072e87d5411aa28710baf4d20e1cf22bd49241c33e459e138838fc98dad414aa09a50be985d9c507a08e69381c30041cba1f93113c8eb6446fa17d3050e8269418ba0d27059387c9c1d360d9b042d822ec13ce0edb05e4891d42f222931187887cf419420d59067c8800e1a261f849ffec39ec5ffb2781177e893e477fb354d05ec4aff61dba0d43101048ff611d631090ff98d7f62fe62b1092fec30043fc231fc94fec2b441d0131fd981a83a4418322ae8977ec299c5bca0c01072e87e4c14ce0d67074d8216c160e0ca70bb3839ec2fa60bd90bec8269414aa0ae51dbec216418b2314c99bec7cc41de1237d8fc988ec475b217d3050e8269418ba0a5506938d5641d360b070572499f659d21f929d3ec89e46a612a7d859182cec15f608670fc48248c3eca0bb89c3ec7d8c2fda0b4c983ec2cec15f61f890fb2822443f7127bd853382d9c1d360a5b054d824ec1c7621e49adec8f9417c20e909cdec39743e7a2781062c8dcd27d7b085b073d4baf6196a1741074049af647ca0e909d5ec2364467a33f8995ec7e4c3ffe0a7f17ba8cbd47a6a27810be982fc410e2273d16d285d8c1725273d872e8bdd4447a09130f9e48cf6100208d912188bb326a7b088b12ee833cc1a863ce8989ec5d9c11ce))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea30bc98ecdc432120b787538fb5a7e6f0a47179bc360c3ee93737862e830746bf13b37852e83a8c17862508919bc2154500217670473894de1d36179b04238fd9a626f0e5d0fc98338c3ec63af09b1bc291c7f99263784c689f3449ae23d70bcd8291c6dad2c378fc982e4c1b261f6319984a0de3f26089d064e85f4c3f121f63192c49f5e1a6a0b4c9debc7e4c16e609730be948f5e173635510bcd82cec11ce2f2d15d04a75e3faa2c2917124875e2e8a203c9f6bc397467aa36d786008397415ea0cf5041a830d479af362d0f9e4b35e16763a0a9a6bc344c5e1124d7859d85c9c11ce33b315d04835e2ef221570487831b44eaf0c0110da8c72c487a179b05f885fc415b6256516728f9d252af178d1d3e8823242af2ce705af8e65c18e63671070d8246c19e60ef30495822ac1556096b12cb822b4195a2f2710da85e6c2e4e3397078687c8c6e2d33978fff834743e3a179d0be48e0c24b2f08a3053a4e65e442e2197174b8979a432f0d4504818f6325d2f1793042987f4c10da1f9310da8dad4487a28750bcd82b6c13760b7b057d8219c11ce2b170be94dc5e17ea091105708ab6a562f0dc30511822bc7a1608e5041c82954164a0bb9183e87e64109208a506e483b241bde0e6f06228d4ca442f1f930456832b419be25e70fe98bc9c436a179b0b938239c2fce17d3044e8284c2f3a1fed0fc4833946bcf0dc30fd94979e5dce0cf3070d8a3d263cf1f930b938239c69512ee78ff887ffc11560a6b04618f2cc17ea0b4906f64b39e2f6a178d13ac8c39c4c5928e790408c39e2f3620e785238fd9e6ae636e897b3c33cc15d537678bcd8ecca4ecf08190f928f29a56cf0aa50fc44cd9e4cfa2ae091b3c349c2e4e0e9b0bcd824ec72cf0c3b1bed4a59e7bf2232504b34859e2f1a2f789f33c29741dd238489b33c5e345f6526678400829745f4e095506aa8247c2eea092b06798386c6ce20e790bc98af1450612fa78400829743ffe24c70534839a412d20d6905b48245c3fae0c3705278393c169e0dcf0be7830bc1a5e0e0105ae87d742ef235269e53c7e641aca0a55044382a1c1d36179b0653829ec48812f27849d82cec3e760e9b0bcd8296c14ce0ea705738be2a6a4f0c6904628cf1c10e60c730539839cc17ca0815070a8d9c41c36091b067983bcc125617eb05e58306c16ea0d6304368f0343e6a0ecf0ff18ba74190a084e99e3c7dcc1cf208c31ef483a8c2fca1fe505128349413d60deb04368d16c1de60df3121e8242c161609d104f88826c17ed24c78fff8d91c1aee0d9f1da34831e164617671a3483a6c198e1f8c9da3c39e461352b478400837541d02096d04908f4d44aca3e749ca3c7f6c3e7637da98a3c2c346a352147852e822d46a72338c9b23c7fc42f2617591d7d82b141d8a09c506e282f14152e1f37065b8253c1a3e099f0fcf8397c14120c5315c3c31a42ef20e7917838231410022b071a65834ac1656172b0779837cc17e6090b0465837ac1e1638b1070a8345413e208c3051c827045df617e904e84fc1e4f9217fa9783c224c3ee608c519838ac1e72760a0e9983cac442f420c61047982bcc2fe60cf3077987fcc3e96092b077582f2c183608eb1c5883854580e0ab911f84b01e3e5e380704ea8f9aa700f0a5d053a822d41dba294906a187cd4161a0e9f0ff189b2c175a0c850570828e455b636b5121e83bbc2fd22a3105374bbee14ba34cb1b82824aa75f708010ff88e9ec10a20c51052883944102e0837045b83adc1cee1f77077b828041202367b0bb888eb418d20e7913c58909413aa0a750fb9823144eba0bad0f9a831da6cf70bd704348f7aa74f72fdb14dd824546ce23f4b070d8346c19e60df30495822ac2ed62445052e4beee18da0b9d069385c9c3e4e0e9b0bcd8216c15360c3b076d8b6a27377086d10614a6ee48760e790400829742f26278b19c683bac13d60cf30779835ac11960cab0735833ac6a761fb50590822d450760edd0fa0823041a8617f505de830cc730a0d389a9dc8a3414b9253b870d8d56a72771f730bb6890f450ea2ddb104d4b8ee18020a410fb08238419ae0dd70fb985db455b52c3b86008edf41cb9243b9588839e47e95283b84008398440920e809fedc216416812fdb873c8fe6a6fb70c6d191e49f6e6da208da9dedcf49412cd2bdb9f1c825ba67b71f930be287f1414a92ddb8fc987db411da0bcf04ef87dfc19fe179d18da85c9a6db70ef1116d827c275b7389506004ab6e1d222e6110da48b6e10021ff1066882b446d2124db8bf687d8c199928db8fb282244193a17290f968284c43b9275b8bcd8ed6e1d4e27811d994cd6e1b8621f291adcf4d41be13d5b8fc487d946409355b8bc987e4c1a5a089d18adc5f4c3fa62c689f2dc5d34133a0d2c9b2dc284c113a092c9d2dc5e4c3f2608e70bf38370c10462d1a9a2dc2e6c51e22f1a9c2dc20043fe20ab119484816e79220e809fcdc200414ba3f4b174d8d9c41c360d1b0679837cc1256176b0bba82dd413aa0dd5076e82ad41d012e9b8400829744f16177505ba827541baa0e81055a83b741ad60cf307758e2c261372e851a654826e180231cb18254bc6e15360c5b074d8296c14ce0da717c548c6e14ce0da71ef94b46e43e635649a8dc2974171a2deb070a824546ce20e1b068d833cc1be6092b0455827cc2ed617c3076e8806c779625cb1c22821dc5655201b840087fc410a20c510528839441402090112168f7ae198a3f6a96f5c86ac10021ff117b58214418a20a5107288280412021fb71075833cc439609d51a75839e44f1534eb853a87cd418ee08c504d68837241d70eeb10b54fdae18da20dc97b5c29742f262e6b10e5833cc1dd60e79075185f0c10460edd0bb5837cc1a36219090b5c39e467193e6b9ee5829725cd737ab10358350c13aa0e7904008ba1457963c511f658ef2c14ea1f41065a8cd1240d70877073c8ba14765537ab840082114182a2e8515e58ef2c4b961f410740832d414ea09d5043b8f2aa4357214b0fdb821dc1cf22e851d95821145956) (ReplayFast.packedGroup 6 0x4841872e87e4cc7020e3d049e8374c19ae1f770fcf87dcc2ef23aef17bc82a3463be2b111e87825fc175a26eeb1c0c7e4c83020ed306eb83bdc1cbe1f7338c08363c2ef2498105d69b00416fd49819ded8f7e2e303176d194f8f7e2c3030a230437506063ee61f933c4087db411da095705e78277c3f3a0d270b9387c9c1d36179b042d8329c14f644810447839142ede27810bbc885342fb144818bbc8f83af1030c013480942041c821779171d542068a020c01072e85db44eee179b0be38dcb4ea021f55056a831041df20c450bbc82fb4169a0bef1d6c88ec43ec63799061c8e8e2ea03372d04b785de45a7145018600839743ed23278b480c5de410da720113bb85e6c13b60a7b0be3830041cba4a010faa82b542e7a178105ee8b73c63dd4a0196f88830ae4030c010520839043ec208e118ff82e42d8030a8d1e879d00663be2b10aa00c300419421790a200cc43c18023cff19df825041a82085104a883544196e0cf706fb87dcc1cf2086d0bbc8231446b617d705468c77c5622261e94ffc33141be131ff846d82b6c1db60e9b0bcd8216c194e176704b387c9c6c713cff8600829041c821f610470833841b120b89040b82a5c19ae0dd71b1785de4172208db066d82b6c1d360d9b0bcd8329c3e8e0a7b073c8a1fc1e2e3c7f0462886d4175a3d0f052b4f1fe118a2e3b060b8ac44151a30c0943fc39744f02372f046285f6418b21f3d06be8a8341c1933bf873c896fc3ee6086d0bbc8fa3a4b7f3abf05628253c1a3e1f9f072f8bd7c10aa2abf14004eafe3ee63f3e955fc5d9c15ce37d1074d8296c11b61f3b1d474e2fe16460a0d134783032417f0ea105ac4fcfe3f2624df04368d4fc2f8a1fc506a785c7c18be0d5f138f4d4fe18020e5d1f6f87d5419aa0eb7061f834fc5b9e27771d0885e6c151a0c3b04b385de42f221f9106088c77c56220d0f0fa28c3dc6a620a290fc4824ec70220e9b1b268381c2e8e09931397830141b4931df985a87d0c62893edf872e8eb7c127a2eee936fcef2c7b953adf977785cbc4eee179b053d85de4118a2df0926fc9d7c106e08b7075b87ddc1dee2f5f843685de4485d275f978f85dc4593e176d1aaf8de7c1c5e246e9aafc30fc1a7e2dcf13bb8e844198a3d0f0bcd82b7c187634190bbc8c3dc14461f911d6c85ec4195e0c110fc48cf644fd23a39078a8fac26f3f3d0f051185de4473e0cc517bc48e7e75b233011d7785e6c10ba0c5d05cd8259c103a369f06628f7e26d3f1f931ffb85f4c113a09ae994fc259c2f3617271b9b4b27e3f2617c50fe28353c2e3e0c5f06af8fc7e2eda271e978fcec7c4c3e0e0e938fc5de4605d3b1f95f7821b414ba3a1f1b388386c1a360cf306f9824ac13e6176b054682dd44b963244930fca93c4fdd3a1f8bbc8a07a543f31c117088f682443f0a5d0bc982d0c1a720c2304de8eb42503f0a8d174288cac1d1e0d8f0bfb890ba4fdf080116f78297257df0801052e8343c549e2def85468ba14725e3bcb1f4582dd263df0bed18d08f73c2e992eef8bbc8dbbe75de26ef85f68317275df0d270f9383a6c10b60edb14d74b3be17da0c5d069382c9c2e4e1f27074d8366c2f36085b049d87d1c18760edb0606824346fb60b350408836545d5e179098b7cb9bc48de1f451bed4b9be18020e5d0faa8335415aa0bdd060682834169a0c111708491be2e5e320e9c37ca82c1d1a08569837c33943f11206f955783c3a7f5f3931051c4bebe151a17969bd7c30043f260a9b049d82aec2ece2eaf05a087e242fa60c711b604a6be2f221f9110d7c5f8410222eaf94dc830026d5f0d1517888a7c4585d2aaf87468d91a655f2b110479827cc2fe60cf306f987fcc1dd60d1b04758ba3a7e5f1f9906b282e126e5f08c51ff249cbe3f26081d0b9983032665f0d7b047d8843a7a5f1f3d072c8800a6a5f0919057183412725f0a8d17428dc3a625f177904628830a7c5f0d8304628364a6c5f0855140089f6c17212a2f86d0833d2645f0ca70f9e488be3f2609d314b34b0be191a338c9a17cd3346dad242f93bb85e6c118a21b49817c23145d69202f85f6831741a4e1727074d85e6c194e0a4714eb48f3e118a3cc89ee7c3b8c1a612dcf8408899826b9f22cf054d82e6c18b60e9b0bcd8296c108e174705a38369c58520ef51f2c48b3e18020b2305a088fa41e2208db056d83a6c2f3608fb0fd38291c3f72302904914ad3e180209510ba8837dc17da1fad0fea85d346f222ba098a7c3b74429f0d6b0bb5833cc1be60d0b054588142549f080115c7820541a2a3671070d833cc1a161f4b0495827c413820ac106e085dd419460d3895c7c8a3c5e22088b05458262c19e60df30ff983bac2ed60f1b17474fa3e118a2dda9747c2a347ff1368f87468999a4d1f0c1107614ea3e2f221f9105888d242451f080105468d6b45d0a35190bba4e23e17360a7b0753893e44f022c3b05ec4dc3e151a0cb505ba4ec3e100209390760828e2461f089115b34f43e151a1f35174282dd24a1f307d1c87c288c2f5d290f9c2d83bc2621f0a8d15054843e10720db89f07c7e4c3eda08ed04bb82f3c3e8a2fba9907c3004581e0e5c9e07c323410ad2c0f8fb48d0c2681f1f93059d85c9c70821f6d0476836727fef3bf71aac88fa47eee3db89dfbc8fa4793222791d0848fde1aca3d289efbc20442fc224009afbc7e4c55ee1f6d04768dbdc7b6e0b9d0bca8bdda6def0c5505ca8bddc1b392af79e7b82e54776e38409e7bc3974676e3a770bca8320c130637cc987bc21a43e8a0bf09fbbc307418b92f77987385c9a6eef0a47105b49dde11ce27b69dbbc30041cba084707238251c1d36085b052d82a6c194e0a3b04bd82d0417e20ea119ea82f6274ef263711eb8a0042ece08e7074d85e6c108e0ea71b6b4a1de11ea0847052383a6c2f36176713dbca00449ad3bb7849d894dc167533b791eb88ada476f0da105ec4f6de3f261f6d047682f3c3efe0cff05df85e74131a0d270b9383a6c2f360a9b0653892da456f2337126b89f342f3624b785238fb5a716f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01072e87d5411aa08f50baf52dc612f20caeb9b8d9d44fae208cf0bc688f3afae35571075b82edc9ae3178d046295d42aae30c01072e90344e8e21f55046a925c64706175f0bbc8eec2c2e308f51dd88211c188e0a4707238365416f20e9b06cd85e6c10b6093b0bb38256c15b6172715d0828ec10ba17f10564895c2e8e308c52dd8551c6757a0a5cb238c2bd419ea48710510835f479ad48718600901c413b20da105a0501c61cba67b1057a833d413b209352bd8c5ff43e7967b199ea839728f63085d0bf6892c2b76369d1073c8224cbe620c730539820541a2a4db138e887c7a9b6317933f988254c1c360d1b058d83c6c19e60df305f987fcc1c160d0b0fa5827cc2ed6174b04c58288c3fb26ab0a358c2abc167e0d7937c85aac610021ff1052e85de46cce0aaf37c896f84167e0b0f0461824e44a723b0f04f085f0c1d020f09076e85cc42fd209d106785fcc6e3a20cbeaf98c5de46cce1f1f065f90cc2ae6328a511c687f6c1d36093b055d87e243eca0891064e9bc8286631ff1189796f84487a088d05c682c3c167e2c2f1b578fd2c1dd609eb06f582fac19e60ef306f982fcc11160d4b070d8232c19561feb064d82c2c145643d10be483c24986260313e18c7f64b86308c30692896129863080104f883bc411a20cd11c2d83a041ade173f06588ba742fdd603184619bf44bba209ed3ae85bf4610021ff107408348419e228d11fa88352412920cd107248d644443e0b62a1e8c7e24109228a2aee8c200419821f410bfa5d74618463e0caae8c2e6c2f36336715708239449d169d1860a83854a3a171d18bc695d42a3a34ed12b6896f84161e0e450771835ba9da3178d0bbc8becaada31f1f065f8c4bc171a17792df082cfc161e2c2f0522839141dd617ef06b7833cc1c3655c10bcd8239ce1a2099306b38a314544170d18bc987e4c1c26315aa068c24fc1d7e178d2ba882254152a271eaba8c5de451cd6751852e85e4c3ffe17b533f08268c14a60e53056b8275c15ee09f705978257c127e08ff0bff835742eba09ff063485de4a2a1715185c689ddaa2a37f910422821b43ee67851052283914143e0cef10da890f46d6a179b05bd82becb0a17251854d82e6c18b60e9b0bcd8296c14ce08e706d389e0417263f4d06c95e146b7c2098eac28c288c1b861faf15188359414aa38a90fdc5fe461cf21f7339c85be46171a23d71ffb5de4615b60b3b05438c1f43f1208910fb28aa341d2173918bac823147276098f29488ac442f4239bb047982bcc111a0b8d067983bcc10fe0eeb052582f2cc5220ab91c4782e642f360c39046182dec15f60ea3041c8370c17ca2f8911fb8287aa52342913148c288c3f5d4291855c8e23c2f360d5b056d82cec197609bb05bd82bec150e172704338239cbe22087f07468230cde215f1185c688962de23401105f2820541a2a086d1a2d8f42c10724a112b08833cc11160c4b06a58372c3fb271111b87834ac2e560ef305f98212c11960f0b1b6d91f82e2230801060082e641d022f890ba08287c16820f1134e05584610020d0b0495827c42eea370f12485284611e609f30679837cc1a161f4b049582d2c13e20b751b8787f643ea21f351c45824e41afe1fed10b482b8417914011840083a8c68a22831077583754196a3510b3f0cea44d7c147e1851c8ec3c3fd15be18bbc8e4ead7c31fff209083bfc1bfe0d5705ab835dc16ee1fcf06cf82e7c17be177f073c85de4e8c208c50fff9ed843e520c550fd499484191e093b059d85cec487a0e9b0bcd8216c10f60ea72ae08e23c49f22781040f82ebc429a17a5052287dbc144a78e114c48ac42f1c31fff2fb082c546ce20e1b0679836b41a163173053f57d863f960c2b0679837cc11e6088b05858db6af6c361610fff9158414460baf1c4785e6c150e08e7112c8ef5ca1420a55052283594103d45618fff8323ce3423bd7047385e6c711e39f4b0b0c7ffc2f7e368f07468fd2c56220c8f0fff8ba14d4c23bd710638e7d2d4c31fff15a3829d43e6a0a7f0bd689c7c487a28b518378caf2e8c31fff054a83a54132a47a10bdf8da3c1d1a3f4b15888323c568e2e85053a87cd414fe17ad121e8f4d4661547a1a4d087ffc14460baf3ed083044154a2e8b193489af2fb431fff1c4785e6c16760b7b057d82a1c11ce083925909c684191d49a1b4509c68612da42a0a8d0c2c8c15b60b47046385e9c1d220ef5044887e241b9209a50664834341d862a0d068c831ec5aa20e20a150c300450ea243d1e9a8a2d417e21f8906d8828a4168217e1156d5a2863ffe0c8f19579b482a1430a5d04469348456222e85136f5bc862f621728a790c5d9c15ce0e9b052d8221c3e766521052a5ac8677ae0a54a590c7ffc1c8a0a450fb78207c77ae5d2195189a702da430a8d3a9053486111a752197428ef2c8841652185d483aa43f11792186dc85ce415b16921856d82cec11ce2df2a890c2f64587617d8a090c31a48f82088d05c68a82c6c8e49c1046f831fc3f6e0acf054f87efc177e0c9f062b87dcc118a6021073c8ba14af823bcb3a009108610020a5d05ba85dd44fde08b506e08c53ac0430c15174285de45896206f3a008c51c16e957c1878785de4589547c1a8e09270470de2aaf046f831fc159e0a9f0fdf82efc18ae08c50bbc87dcc737555c185cd829ec1d4e3fe51aa6893e2d3830d651c38527063fce2aaf043b54706180209f5220082114182a310f2f20825041a82095106a882d441d120989067b837dc2ef21f732a6085f5c148a0e450b9b993041a6d54c18bb688d6ac98371410bcd82a1c11ce43413fa083a0c1232352f1f8385f62fe830e5d0f9e8329c154e0e9b06cd82fec180e73410bc282954194a3ef0b9a0c7e4c1e2a176513da50d063f260e5906898220c3f0a0807074d821ec14ce0ed907498238c100a3630b8a0c39743ff60a0707538d4bc7a5d5e41a42083a5c1a9e171f062f8357c19120c010fb985de467b60887054383a1c1d36179b042d82a6c16b60ca7053d83b6c47d21791064882a847fc9) (ReplayFast.packedGroup 6 0xd510ba893564113a6ea8a6accc79c14260b2caaacc29141c8a1779127c89e04a812214d06375c5666bea0eaca8acdb96463ce0c9d0fc485de45ff96e59860087e4c1aa60a13044e85e7483521fed06728debc3f660981072e85de47fca27812a049dda413fa0b58aa2cc35ac7c8a176aa22cc386c12360d1b067983bcc1be60e4b052585dac19b208d915849c3a42f317799b10c96662af330d932a8c82e4a8f330c010fc9916642fa631e70fb185fb4586e283704c983a0c3f9a0b4d0fa687fd418421734a2ccc284c5dca5b18acccdb4644f020e8304418329c154e0da7074d8366c14b60d8706e387e1c104e0c5b05c685de467b65898a54cc5e4c3e922f5106c558a6618020981042c82c6415b16c9986008284c113a092d05968268417697899b8b487e22b1331f93059196c642fa6313718f385fb413260c9d141b87f343f1209c305a69a4843fc231f4ad8cc284c113a09930bce906a4149a2a950496831c417696d1986c982e4c142655198589830043f26177919ed9e3a47be617d306538238c16661763069983a6c14aa279506dd821ec15ca0bd90bec8f42c13720b190fe083a42c4330c0104a8835442ea20e8906c087e047be60ca7055383a6c1b360d8706e387e1c104e56a93bf49ffa61b260b9304898284c626d77e9844182e342e6a0bb51f2d5efa611d61ff31afe8853a97d30be512ba8d9c2a7d33b332b5487cf412264068aef4c2c4cdbd30ee304c9537a65d7a0974baf4c5d9c15ce0e9b052d8349c3e7639d0b4f4c25e43f3269c1047d833ec1d360d9b043d82a9ccf620bd8bb74c246473f20bd8b374c24ec16761f3b074d85e6c14b60a67075382b9c756542e9931685e6c17360a4707538b4b2e9d30d6b14f482daac9d30b9b14789e3a615360c5b074d8296c463570e98400829743e42099904ba836f41db96f69874d821ec1db1776993c096bc2aed34009072e59da63ee60993053382d9c1d360a5b054d824ec1c763adaa1b4c30041cba1f55046a8277c187e5d88aab4c2a6c18b60e9b052d821ec1b4e6668a4b4c32f41605716985728e20aa2d30aa906d487e2282d31fff0bec95024429a081f0fb785e944a316669872e8e3d450b217d8ad34c7f2c14560cf305f9835ac1c360beb1c5b5f1a618020af5067a830846849746986008251c76ee0a5b0410825ec2fb16869b5f882c5290d30c013fd48ff94650220bea034c2bf42e597fa984bc8e23abf534fa917ba89e029f5332f517ba89ef4756567a9add48325c3eae5da8add4c7e4cfb5217c50fe28317c875163a997718297287531f73138f5f6a6e5525da9b204833149b53345b17938e59c2f3608e71d6d87f6c1c760e9b052d8329c16ce2f8aa0d4c2cec2e4e4c88af54c3acc13256ea98be9826743ec61f4cab54c397419c629f504665eaa62fda099d11ca83c542e5172a9872e87e4c170608430521830bc3f3e17ff04ee87f7411a608930fb98331488522367371487fb49a525729074d824ec72ce179b0bbc8943aae530c010fed8299c17e217f1041882534168209930fd8836c41e261f8925448319a9a530a9b04cd82e6c1d360d9b0bcd87f6c14ce0c67059d82fc42fe21f8904a682ec471f16e298bce9e8a415362c75074d8a43469e97a298bbc9f0a41d361fdb05f88eb6c521a4cc9069d5f0a612760a271cb383a742f3608891287590a617da6f48a214c2b34f1121fdb041d830ec14760e3b074d8366c2f36085b052d824ec2f761fc705c382f1c2e4e0e7b05b39f724e5121fff0fdf96b246c8d7dc9860087ff41b260b9305899ca242ef2330105ec85f64b99276c90ff682934133a57310fc482d642f620da106965db262f3a0c9d0fe687e242fa2174cad64c3ab410d60c6b0679837cc1c360deb1b388ce32b9930c01051085cd299930d9b071383a72a99308c50bbc8ab6a89933d5b0bce5e32610f60a7b073d83a6c2f36085b0bb385c9c1ace2c370bce5bd263f2649490476833b415da0bcf04ef87dfc19fe0b530bce82c9c2e4e0d9b0bcd87d1c178e0ba7061d82e34198a6a890bf88338c1a9a38bea4a4c3004a8920a41072087d8411c20ce106c48335c1bae0b8d062e8ae84164e1f270bcd8366c10b60967066287d1c174e0edb048682e4416f22a1eaa24c7e4cdb120d4f0b8f8317c1abe175305c6831741a4e0b270b9383a6c1b36179b06a383b1c3e8e0bc705d3830ec189a0cc5354485fc419c60d4d077a8e2fabb135ff10baf5b6261cba5589049e9ca22ab134e8905c69c54418ba179b069382c9c187617c7074d8366c12761f4705d38c5ba9d130cc51efc8259c2f3617271d4a5ea262eae0ad715055aa264fae3da0a544c366c1a757289872e87e4c1c7a1f83062182e3459dd6c8985c691222991338310bce5d22612760e9b05338264a891317792c445e226514a238cac44c7dcc118a4980a444c26d41d397089857a833d417b217d906d08288416816f098ff68e0129e13096705b38d7e42f360a5b0b93838ec61f16b09872e82a6c18b63965074d8296c108e0da71a6682bd419ea083506fe87cf28a13097906d75e426164a2c68ac84c2fc41cf6085b051d5c4263f261fff0fb6823b42efe1f3f0bc682e729c1308fd052e5d8261dc60da4ab04c5e348c116609a7f885e4a8c134a090bcd8239c5002262ca504c30041cba0b9b052383a9ccf620cf5057a828d41c6a3cd6aa04ceff42fb164098bca8a0042ece08e7057383a6c2f360a5b1ca3580263ee67370a004c306414323a0caff8c237c131a2876a7f8c222c1316353d067987fcc1dd60f1b1a7c5afc63f960a2b067982fcc1ad60beb11d95f7c612f221b51b5a96bc42f363e2f05bd8239cbde179f1986c82972b3e31ff10bc982c543f4a086507848254c13da390caf78c7e641aca24d907098344c10723883153e5ebc612f25af185338359c1d36085b0653839eca24142f1854385c9c5742085d0fc98cd9c55c217b317b4513c617260d9305718238c7de148f1860082e6c14f60a4707538d5cc168267b1151783762eee30ea704b38c102cee3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7b3b7485f6283cb0a6706b383a6c10b60ca7073d8853449f166e587098d79a8dcb0a2326725eb9610021ff10fff8334415a222db055683c241d025ce5858e8344418514ce58fff82ebcff52179b059d82dec15f60a870400829743ffe4725325285efc107208c333328207cb2ca3671070d8346c16360cf306f982fcc3e9609f30ba5894e43fb20cbd1d879fd641d020b7d0bbe832c497d15965852e9d19419e6088b06a590994162a082b07798232c4a720cbd2b32c5f0cfeb166658fcc9a7a417b2089107888a8c410f60e9b077d8920a84cb1ff10fd283c2410924c6586e18c1f2e8cb1ff1052e87ffc3e961fcb057582c541b8617c305dc8c1f416061f990424832f4103e25390fd285d2c1e120bf3074556e9614ba1fff17888222c15160e8b0679837cc17e61f4b057585dac2e963bf1045f93a942f360a2305d791c942f7e08c3129c85f0c92d15ea58fff9da9473e94ea58536886d2ed4b1fff3fd485e6c15b60b3b05bd82bec150e08e73652834545e226609239285efad94b64a5041c92c8414da7b24b252c30043f260aa507528b864aad21f893bc883acc17660e23044883a446b7a1f3905a0821646ca9472586c688962f64b1ff10fc987ffc50ea7df12d7889ea4103e3e2f05c98363413c60b330bdf85f4c14260eb3053f82ee460fa0eb1078c8212497d25a6933048a51416294e258fdc821e42e520b39042c85f641ae2087b074d8376ae44b17b50fff82c8ce8c208ad121e8a1d4436a179b056d82dec15f60ac7061c820e414460baf13d498096a28a1f8ca012c30443f197fc5859d82a1c11ce516935905df163ffe6751045691e142f7e08c520e294f1477ae69c4a9e2c5d9c11ce0ce7057383a6c2f36085b052d87f6c10f60b9b075387cece50969c58fff95214191e0cad2d82829fa838b0a8d0fff93e14191e0cad053f92b143f2a6521049d82cece88a173aa562d09142ef264e90fff9cd14175e25c11788830e43fe217930fff969a4641223b307758ed6c487a0cf30bcd8386c1a0e0f07368282c54174a17a50632829944e3e081f078490c1412a573459dad8dad4487a179b065d82dec15f608e706f388964f48a083928a28c0bcc08a1f651a488ab6aa28b0c01078a93914152217e11fed836e29c8b0c01156d83c4416820b3528d05e91618224a4511878ab6a948b1f93052a87d9411ca7604a122c215477ae176704738339ce88b0e9b0bcd8216c10f60ea70fff97a14ff522f1112e082ebac08b0c0107888224416824a050fc453e163f52313d1deb85de48541478584fa83a34cc1208c521428215418aa3bd70bb38239c19ce0ae7074d85e6c10b60a5b0fed821ec17360ea70f9d9ca14647a1fff06478bc44bd0b1fff13c0893e4ff5255c110a682ebc103e1f6f0bd282894d0d172858fff9a7e4aab20c8ea142c7ffc910a6105053f832b4b10a0c8eaa42c5de47a6a2875121e9a7e2b10b0c010bbc8912a910b6085329089d6c167560858bbc87ffc16463b5b0bcd82b6c16760ac7047387e34f1d25a04ad82c7ffc148a0e45040f87dbc2ef22e9ca182c7f4c5d3a084906d25b4163fe217930fff82894164a0d250fb78254c1e122e9d065985f24f13161058fff822fc14fe1fa933a8832b4191d76058fc485f4c1c3a2732a302c7ffcd40a17bead02c9ea473e96a05a7fc94812940b0e1d07188abd2a40b177936028839cf80b179b059d99482d80b20e70bcd82b6cfbf255f9062d83a6c14b6087b04238369c1cba67b1057a833d417b208352bd853fe61b2a0b9531fc82a6c18b60e9b052d8211c1b4e67b10fea82bd2c7f337770bcd9f7e615b60b3b060085e447bee2df4aafcc5e44435e2df4a2fcdbbe477ae6d78acfccdc24172569f9860087ffca2d221d705f885fc43ede0c4521bc5bbe62ece08e7074d85e6c108e0b9b07538d0bab5f339090601835ac16d6176b0475833cc1de60df30ff98342c1c961fcb05e582a2c1a3617f317888d9c4499a67790fb8832c43e622bb51e2087d641c4a0f05058a59de610021ff10568833441d020f09054c89b2413f21f58a1bcca454103d7d79bf3c85e24f8f16d7986c182314d6121779333c8211c1c8e0947074d8216c14b60ca706b3825ec5c697e79b73c87e546bed6e79bb3c8f6dc79ed7679842a8d7daacf334d706c9599e6180241b9057a833d41d360c35043d88edc1681627985ce831541b397c79a23c836dc2e3e436933b8831546762340ea23cc7e4cbd721fc5041282adc1a9e0c890669831a42ef2202f0bca8839c2f361f5b056d8249c2e4e2df50bc885f84ab720e9b042382fb43faa0b9d047a8d73c91120c90aadcc300415360ca720dc82d04cf62094705508296c12f60bd8a0dcc2a6c194e3ed6af5cc30041cba7b390bb487da4146e0b810bee82fb43faa7cb9062a82e543f2a36d91a075f2e64eee179b04ed829ec3f261779056c85e543e8a0b45062e8349c164e0e9b06cd8351c3e8e0ba7077a8e2fc5c4a27b10499834c44ea17b39b59c831a4569d6b3986348f3da96730d0b1a8282c2aa6730c7105a058ce61aca0a5510b487e2411220c9d05389e4e2aa731f8917578327450a17939bd5485e72b2731fff309c5a4e614ba0edd10a38cb242ed5613985398d9c41c360cf30455829ac161a388105fa83b841bd97a399e46825d2b47367a905eb5a8e6dfb26839065382a9c1d4e0e9b06cd85e6c1b0e0dc7053383b9c3f0e0827059d8239c8f31683993c099ba42ef25bd90bb383a6c10f60a671e365bf661a4e1727074d85e6c194e176704b38f7cab7b378e91ef98299c1cce096706b383a6c1b36179b042d82c1c120e0e7b266c5976654da179b0fad82b6c167609bb05bd82bec1e0e0a870b9385e9c10ce08e706f385f9cef320a6707338359c1d360d9b042d82a6c2f761fc7065382f1c1cf64758a66cddda449f2540910a695da4c1b2179d20d485fb43fda0da511ca58366193a089d3c4c5fd6614ba0edd05818bd9c1ad577598f9882f243ea21f70a3acc7e4c96b217c50fe289c7a96b35159060087e4c12a2) (ReplayFast.packedGroup 6 0x89d1b2d87f1c1d3625d4a296c371c178e0e9b06cd824ec10762724a896db8b46cb60c270bcd85f9c66b56e2d8fc99ff341cf27ccd259c970b4a02a1f89049d87cec1d360a5b06e382b9c7f060b4cae16c7fc42f921f650448832741e1231e710ee85ca42f360b310be387dc43ea20cd115ed5ff36111208490ff6907341b8e0bc70be391b341d360d9b0bcd8376c12761fc70bb382c9c197617a706f38c79c1ce2172d15fa8a0dce7ca253b06798342c889a3a5b16488262a839b174d0fa8839e4dd9b1ff13e6683c243e624b390fb851b361b8e0bc70be383a6c1b36179b0bb38399c586e31e6be66c262ccc121ff3078d8d9c2e99b0a131b2d8364c59ba1fc6bc66c20043fe27be9077887cc41962205ab066c343c6a6217d9061c8281416314f4d8fc9832b415be365b39a683174169a0d270fb18c9c2e69b1f930bf687fb4ebd217d2bea6c35ac2ed60cf306f983bac1a363671161751536124a714cbca6c7e4c75b223b117b052536118a678cb8a6c20043fe2179304a98358c10ca59f1071283c243e62171d27c651936585e0eeb04f582fac19e60ef305f9835ac19360a2b052e85f0c57aa0edd04928258cb3e1444d8ff8821243fda1fe13bac83c22e09b0e1b068d833cc1be60eeb0bb58efc4f3e14f8d86148344453fa1f70b3c6d7634f80a7fa8bdc6c29141c8a0c6eb5c6c22b4b4720cad063b9976476b6179b2178576363ffe7fa90bcd87d6c15b60b3b065d826ec16f60afb068383c1c150e0ac7049385c9c2f4e086704738379c77ae66f5057f827fc1aae0d7723fa8323c3ffe5e0d078a9ac34115a67511df8835ac2ed608eb0679837cc3fe60d0b054585fcc5e222b112786822943ede6f0d87228db6a9e1b1f891d34822441d225b0d041c93192b61b0b2320125ac3650ea27a9308687e2411226d0d0ffe839e4e4496d0d8fc996bc417260d93059985f4c1c260a130759826cc60fa4e25041c5843616460aa5041c98092bc1b1f930fff829541aca08e50fb28207c2fa61f89052282124b01a08ad143a89ea44bfa3d830fb182474172608b339f282034c08a0e90ac06d9d4477e20d6b0bb5823ac19e60df30ff98342c151617f31e208bc445622337ca3fac5e4c3f2649f5052a8359411ca1f650be987e243fa675f50456960d4cea175f586008f4d4bf5217f105f88db9411923334a4fac300412da3d350bf882fc419921f890448836c41d2256f58be08f9d2cdeb7235061283c5498ea086d0fc99105485e24595044685f4c9a6a53350ffe89e041d065be1065382a9c134e0da705478263c17ae0f0f074d8366c10b60a5b06dd821ec1b8e0a670603837ec138e0c5b1e85820e41cf208c32a2c909d4181e779922ba83114101e08a5379a515d63f260c4d2f9a83004109208a506e483324101e62990fa682d041cc617412d3a833cc1c36367131d4569d614ba0e0b076583b443ff262758bf48e12284eb1f99070982e148fca0cf8a63ac7e4c2ee257b50fcc9bed48b2a72510be98f42c8fca083906d282ee41b920bb30bce5bed6115a67510ffe9f8d2af6b08010ff89c6d414a20e510bbb82bdc12020b372ada822b4cea23bf1341a835ac4f223b44aadad0bc48b2a6a39299a831dc3ffa0cad33a85c6d63f26086d220a90bc48b2a088d0be9934d4a66a1ffd13c083a0ccea20ca704d38369c195a0e9b042d8296ccbb20dbb043d8371c14ce09c7062d835fc1cfe0c4d1e85820e41cf2268517428ac44ee6a5f3586d29bcd660fa0ee32f545dcd610020c01045283724199262990ba682d041daa4de8a99ad365457ea0d93053383a6c15367af0a69ac20043fe20d6105b085d5c15ae7a89042b8efc41ad60cf30fa5839e47b917e358fcc82f6410f60e9b054d83bec7a1647e51997833e41e22089116785c8d63f260a55047287d942fa61f89050e9ff543ffa6751045690bc4afaa179cac1acf11477e168359df882dac1de60a4b05e5895247e897fd5843685e7450ea210d2d7895e62afab65d9108659f5610020a5d0fff829a41cd2096906b482da4142e09170feb830dc1c9e0b4f06e785f3c105e0c2f0497834bc3ee65e150ffe823141cf21f930bbc831a4151a66550bf291d54171e675505fb829141c8a084f0fc790f94ab82179b059d8239c1bce17e7206a829542eca0b650be987e243fa60a1d1ef88fd441c863faea06ac7e4c1e2a0ca5045285f4c3f120a9d337259d562eda5094a3aadfea42f360adb059d826ec16f60afb068382a1c2e4e086704739b9541e2a715505fb85db4922a0d9322ca8afd49b297155852283914109e1f8f0fcc89d9c8fc96e55852a94c541aca421505fb599567b527fa90bcd82b6c167609bb05bd82bec1a0e0a870b938219c11ce645505fb951562eda67a8b22ad41543fca2f110445833cc3e965f112d0a541563f267b9504278359414aa086d22ca9c9442fa65af107098364af72b69950612821b4882a0ccf22ca9365410922919067987d2cd4294d959a2d9ebc47a16760905c9516563f2609a50f9991322d32b0a55047287d943f260b3b065d82a1c124e172704738379c3f1217d304248287452320cf3068587d2c3ec608b30721952542f3a0b9310869e3a47b055495845682eb41d9e0eb1067887d4417920ae1071c5425618021f9310da85e6c6396243d143a83c1c2fe20bf112b2984541682321506d88354cf13153158fc985db4436a491505c985e6c11ce7fc506b282394109e17d306228238c3f1d4915853383a6c15365af0b08ac30045bba1fb11334578561cf24a15040a8d9c41c360cf30fa587c8c14715a1586679a85611860a38a50ac31a4118a0a8d04369f052842b0a4504275f0562ef24415066785e4c7bd208c305928ee12882b0b8d10615e0562ece0ae7074d8296c3fb67fe4a80ac7e4c2fda1fed18e85ff963e762724aff2c349c2e4e0e9b0bcd824ec18762724a3f2c2cec16f60afb05438a8c4421d73e5872e82c8c2f7a09c2a1f2c221c150e0e9b0bcd82a6c194e0a7b2a0459796b3f20d92a2f2c397414ce0d67074d8216c194e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1733052a82b94171a17b904e182a441171498385899860ae3070d671f5e83b62c3071f9305c691a0cbd0709930fb185f4c2ece5683874d821ec15b146838fc98299c1cce0967074d8366c2f3608070bb382e1c178e31e70fc285f4c2e6a082d1c3e5120e1446178ebc41c7e9c16460bb50f96839c414520e291f2a5020e16263f2ebf81c384c2eca0b84b781d4ff4ae06088d189755c0e6cce179705db832fca606177133aa82ae4f8795303a18182c3ac607454d2cf850c0e625e441532ec82cfc2e7e70031b579a7447e967ccd17939f00c17ca08151b388386c12360b1b067983bcc17e61f4b0bc585d2c144608010fec8230c855a3b0f19a683a0411625ce4be01c7fc487a22c2f0be483bac13d60f09067983bcc1a9608cb05119f0c2e0071ffd1a2d886d42f3608e7257e82f642fb2328d060096bc410b22c3705a0906a43f820891156d54ff62f6a0a8d2efe50ff683ca65e4befec2ae4cf195dfdb89e8ea44c0fa5cfd0bac886d45e4e36b50bcd87d6c15b609bb05bd82bec1a0e0f07049385c9c2f4e086704738379c144666f50ffb56bf611860a2517a152bf610f60e7b074d8216c194e0d6717c5573f62eb221b517938dad42f361f5b056d826ec16f60afb068383c1c124e17270bd38219c11ce0de7217899764882a557d0bd083184bafa3bf1047587fcc2fe62b11051199bd41c6d5d7db004832b4d71a2351323e555f6f2fa60090656951f2f2fb08010ff887ff410063bf106b582dac2ed61f6b0475833cc1de60df305f987fcc1a16092b0bd58306c15160dab0bf99c1f498fa0c5105289ae347b594c7d9788911f4a8fb0a23323ed9bd4135d447d86569bc3416de1f35243ec208c6171707d8771907941725607dbd448340c436a2f271b5a85e6c3eb60adb04dd82dec15f60d0707838249c2e4e17a704338239c1bce0a23337a82c5a9b7b290f10a75d6f69c124458aadec7fc42f260ec504e283714178a08970f9b8253c1a3e179f05048314c6cce1f1f2e5e9eaf418ea087530045eaf6e27a0a0f158885fcc41861ff3289e823ac195a763cae5ec2a341002713d050785d6468b64415064f8e6eca27a0cad0f9a8ae1c3ffa08031df8984f41ad60b6b0fb5823ac19e60ef305f987fcc12560bcb0bd58306c1b5617f3073a821341baa0e81055882f3413c6081306c982214f5e20d990f975c4f62ee25454a89ed97641d3d613d8522839141dde0a6f22f283b8c1725763d9df898022ac7b175924a6598f6b8620f08a31ec3b9467097a3d8bc9835ac2ed60cf306f987f2c1a367909058a5f0f69fba0b0eae1ec30041cba1f55046a88e0c7761643dbc1e8343a887b09f53ebc5e0f614ba4fdd046e83374145e083f05ff8a55ccaba0cbeafeec200415026bdca7eec200497ba0a81053482d3c1a5e295735eed9f543e9d4bdda40e9dfb4c3ba088d217895744476221851a98889e42f360c3b053d8291ca3ba2df11ddc8a13414a951dd854699dc2c3bb76dd070b8265c52ae175933c685e5aedbb0c01072e953743ed208e9061e8b7c414f60e7b0bcd8216c147617f10be88d80454fa08e525d6553768aba0c01072e87e4ceaba08d5056a8310411be0b8d19ec8935c75b223b12784886146a622dcf1bb09e5342fa6179b0fc885e442fb60c270608822446cb63a39145882dc2eabb29572358995762eb25d8ca2aec27d41cf25be134aec30041cba1f55046a82b541d6e178106209e074b1da532d056f87cd4d83a5b9d070a85f94d0ba7ccd161783bac13d60cf307798352c11961fd92c2e8d8043f323435056c56176f1da1ff0b42ec7ff414063bf10b91835ac2ed60cf306f987e2c3e960b4b0fec9e67417de0c4523f056e76d53a1ffd1df8835ac2ed60cf306f98226c15160d1b1b389a674184a0f15340e9e6766c021f9905ec5a6763fe217931dee9fcb4f15a0cb30be48d65448aa0953078482e4c1dda17430b928398c1c656a9d8ff887e4cf99a491d1dee9fcb417de78ad06a9823942f9208911aca89154472a3c79052a83c241dda179b07488221c190e0c3b053d82b841d360d9b0bf882fc411f6095b0fa8830c4129a0b310708825bc1326792107128278c1d660f1925f48e3cc585e352906f288132923b0c25078a9a0746c021f99056c82ba4943a3671161783bac13d60cf307798352c11965c1ca50ec386c16360cf305f987d2c2e965c1d8fec9a852d83b0a5d06818fd2c5d0a7d4d1de49e8e2f03b175f11c1985c2d03b5fed05f7520761cba1f93069e82cf43f46086333b457fb6cfda088d3af69dfb61caa174f13ab59fb685e22ed510c28f6e4a802179b0bc885f6c11220b712ff28317410ba089d39a65d7b6ecda4bad0bac9c7b42f6a678d04cb839e4a3d971eda256936a2a3db0c010ff88397411264da90faa8235415aa0eb7062094cb4c8520adf046f912b43e6a704d2876835ac2ed60cf306f987d2c15160b4b0fec963b4f1db52ad3c56563b62fa21fed0bf88b3b42e9950ed8ff885e4c77e27ccd3cf883bac13d60beb067983bcc17e60d4b04d58232c19560a2b0fec82134bcda082304a985d0cfcda516d078485f2413627cad133a8229461ca38dd04b7545b63fe20c49052485fd2fcdb3c8d052e579b63fe20b150fd298ab2ecdb0c01072e824546ce20e1b068d82c6c1e360cf306f982fcc3fe61f4b0bb585d2c13164ead0fec92eb4a35a4da90faa8235415aa532d32148237c18020e5d255685f443fda17f1041d8f4d41b361f55056a82f1c2e994bad8600839743ed208e904208b7c410f60e7b074d8216c1bb6093b047d828ec1b7230f713928224416e151ad8ff883adc10120e0914ab9f6a466994ead8ff88385c132e0c0904849ea2452ae3bf119a652ab63fe27cad2956c5f24c55b0f092156c27847b917cad860087e24f15a0b3b0420831042f367fa8a256c8e0c66b178ad8fc4824ec1a760e9b06cd87f6c17b60b71187b5fcb68e5a1f89280a824ec7d2a0e9b06e38e1f28e5b1f930fb2891549e4223f8a596c2974c4ea6a14a996c7e4cf02a452d1c3e85f4c1426) (ReplayFast.packedGroup 6 0x1ff10bc982134c0e60ee524398214c102674e904148e484163a17cd056883ad41d0148738bc98254c1ac63658b039c7fc4162a7ae50712889c43ee14fb3840f9dece1186463d3d1e59ece6ce20e1b068d833cc1be60e4b0bb58e4247cce0cd8a1d9c7ffc8bf217beaed9d66ccd5661f3ea6d9d9ec48a660af506ca923c4126a2c6cacd9d26cca366089ea4d9c7dcc11266ed2a8d9c288cc96561b38600839743ffe1f55046a85c7c13be0bdf0634925c28d671f7337695eace3ee674d2ad59c217cf6656ab38fc987db411da0c690bc698cccee660b9cae59c2e543f2a30e72d995d2ce12be08ff3d99592ce9166171f04ef92dc418d25c3ca459daccc3f267b330fb6823b48a126733388498cccee670d271f1299ec2ce67178d1b7b51cce1ce64932bd99c31a4ac115b33862a8d03ad6671f932599c5f143f8a0c6921d458cce2f1a1779313c8349c2e4e0e9b0bcd82a6c8a65653385229e3328a670c01231983972b2670c013b1983972926708731b388386c1a360cf306f9824ac13e6176b35195d8ce4102179b05cd918ce14f60a470753991c2d4670e5d39e9828f41c7a08c5063485de4f0660abf1df89ff4c1d1e2f7904469c4f2f0670c0106c185e346602179b05cd829ec148e7088bfe9cac448fa636ef0fdf83a3410027353052e51f4e10020a5d044682e34e6a61fbeb9e9c200414ba0e5d0fc99bb4c1a7a1fa30431831a4bda60d8f046285de4445e09bf1df88ac4489126c8904469cd4c18fd5ed3866299da2dda708c5216953b4e3ffe0d17051b8353c179e1fcf071785cbc95a708933969c7dcc118a086d2169c31a496a57cd39de482364a8e275bca669cae24574174d3863485de4e4025092a269c300412a20d5111ad85f5a91a717f319e48fd2aa1a7434107339fd041b3617fb1a975bd4e180279530bbc825441aa254c10beb5ed4e3ebe08c5106b5ad4e18d254c8a5a9c5de4a12573538be187c8c1dba09d504ba832d4b2720e80a6a9dc1348c99755384288205c176e0c693ca9c23142ef253fcb4a9c7cc478e94953bdc98dabc191a2c2f330483bac13d60beb067983bcc17e60e1b064d828ac2ef208c5312983154487a6520b129c7e4c3ffe0d832fc98207c14460baf3fd485e6c11ce3bd7143a96bc417260e632cf883094605e08e5137a57e4e3ffe55c10bcd8239c77ae4a933ef88e7d2f7271fff0bdf836348c094b938fed830ec1d36179b0bb382a1cd6415d938f9d890f414b60ae71deb5564eab825e930bcd85fc417e20adb059d8239c79ca0bb11deb8f8547ce95e938fed828ec1d36085b054d8329c1cf667b12a0456a4e3ffe77c5045f52a4e1cba1f93054d8316c72ca0e9b052d8344c1c260a6706d387cf4446a17d2bc49cd99c91260ebeb449c29ec44d948938bac9f7f4c5215093840082974c6266d13072a825541aaa0b550ba78247c2fbe0e791b339105416be1f5f07468835ac6270a69052782d3c6cce5fdcb689c39e48a254d13870b99574162d55138656936f2ca276de9150c5144e18020e5d2ade9118c3eaa08d5056a85cf4132e0eb7041f85e0418820bdd39098223485e2179b052382a345e6e175eb909d3b8cc0125ee30bb89104c11be0b8d21789c78c2f363f370baf5104e13ea7ccd1fa58bc44fdc60cad158882b7c967271e31e989cf8c17de0b1331f185e6c167609bb054385c9c11ce6338b9f1c2c14148a512cb1f1c5f1c184e09670b968d96c13260b310538940541dc6174d04b787d441c8a1f70b8f1d0bc42f3617c7061393d32fdc72383154157b8e7a620ab9321e53b8e3ffa7f6321788bd242f360bbb052385f1c184e09670fba82e4c2ebe3bf106b585dac11d60cf306f987fcc1a160a8b0bf983b8c12de60cd27a68ac445e226f0cbfb1c2e34470608df04018280c77e20d6b05b585dac3ed608eb067983bcc1be60bf30ff98342c3f96092b0bf58226c2f1617ab060d82a2c1a360dab0bf98d9c4bcc60d0f05119a574195d5e638fc98ac445e225463056f9d3348d9a387d0be985d9c1d360a6706c982e4c16260e63077182fbc12de7b8d31815518e3e6a0cad243e5118e18020e5d0fc982c8cde0617690fb4823a419d20e17041b828bc170208410bee830f44342088d2e118273cb9461ffd076c821ec18f60a7b073d9e3241d360d9b0bcd8216c17da17ed0ff68376c12760abb040385d9c2ef6090705d3828ec1ace17d30fc482b0c17267f0311ca83b8c129a0da5065c82a442fe20d713d545728ec0120b8d0bc682b3c119e7d4d3e66832b42fee1ff10fc99b08c5be2087b063d829ec1cf60e9b06cd85e6c10b6093b047d83b1c2ece0b8705e382b6c14760c4d0b9a85fc4b1da387d0fa887e2459ae17d30be483394145226d511ca83bb419660eb3078482ee41d220c250bc782b84c4460d1516178f83413d617430779832acfcda17f4b111d2a64409a0a733cf85708e159a4c22b611d642415b14c238fc99b70c2fee4fc30ffe9808ce3060b930fb185f4cded21766b011c7e4c1aa6089d050995f0c1b254fc38fff9c564c01157c385338259c16ce0e9b0bcd8296c3f8e41a911ea838ec2f620b2d07268a7fadb8717710bc687e4c119e60c306a98227414264cc328e194b0c189d51c385919fc0c2eca080706038281c1d360d9b0bcd8221c1a4e1f6704dd8219c2fce63391a2a54b0e160a568306ed823ec2f0e1fc73c415330e12760d3b074d8366c1a4e0a670fc38209c2f3a099305269b262c1871f9324c18313c148a60432821894542fa61fd30bf687d8c17261ffd05c682b3c7e962e851b578ac448a86093b074d8361c1b8e17353ca15150e9c864482bca1c2d3449b61fcd0fa88c79cdd9a179b04248276c3ff62bd906985390ef4865c4305e38366c18f62df0bd21c20041daa0975045a9a4e4196a0d430740964e457a95c4385a68936c3f9a0c2d051687d4463ce6ecd0bcd82124184e28db0fc45410ebd061f92b021c7e4c16460a6707338259c1d360d9b0bcd824ec11f60b070fd385d9c2ef60ba704f382a1c63ce17d3141b832741246))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeff063487dccacb6177904628dbbc3f7e0e8d3e66919aaacb753eb055f5996ee7366f9b276987e4c3ffe445b0be287f141c9e0b1f0b8f82e7c1abe761b063487dcc115a271ea22dc7ffc90b60dff06ab9da6a90b70c693969834bc1c7e761b045691222bf3708ad3b0d5be6e10021fff044083204116e0d77077b9d86c3ee608ad37695ce6e10021fff04469ea24cb360881041b822dc1aee178d284d5966e9da61fff3f4d8393c163e171f05cf8357cec3608ad27b55fa6edd360c69234d5ba6e3ffe0dff3b4dc5f3c1bbe0bdf2b3551a6e10020a5d0bc682e34bfba749b3b0d8395412aa0d5505aa838fc3ee67b52ba4dc22b489360e3f23595126eaed649b3063f9f3342ef208c531955426e10020c81075b83bdc99d66f1b8fb9822b4eaa5771bb4b587d3aae371f930fff9cc6c3f261fff05699b46c1bfd731bbe8d8374c1dfe0b6d2eb55f46efc360e6d2ce55b46e8a360b6d348d9646ca23659caa28dc223c1a1e696aac8dc2e24cad5691b85cb836dc1a7e611aa88dc33fcfc35611bb0d982db41a1d7e1b8fff825dc86d6177ea70dc5ed4cfa9761b8fff9106c2f6a541b350d9048416ed6a1b8fff9486c82420d76a90dc7ffc9da64121077f837fc173e0bdf0bbf96a4aa8371fff20908355a88370e5d0fc987ffc9da649eb2ff5834f415a60ed334b5837fabfd70c010fff99bacf7d60d4105bb833dcd2d57beb8fff9cfac17be0c3f2ef55cfaeebd653eb8fc987ffc17a66b6b077f577ae1ada61b2b6f5c7ffcc6d6177ebaf5c7ffcb3d60bdf0bbf829b4b39559eb8fd69a7aec3665db2a4f5c7ffc117e0abf0f9f85edc137e6ceaaf75c3974edd60d3d34b55dbae3f5a59b2ab75c335ce9d566eb8fff825dc13be177f0fbf833fcc5d6675131b558bae82420abf0f9f8233cd9d7086d2cd9533aecea20bb6ba75c30043ffe0a41072087d8411c20b57046b8275c1bae6f6b0456904843f5a1f96b7b5c7dccd6a54f6b8fc992ccc8d65576b85cb836dc2e3e09df069f91acad6d70d6d0634823142ef2746ab1b5c35b4bb65436b844782db4bb655d6bbae59672c1d1e086904629e72acad70dd7060b82db4dd95596b8bdb9a5ae1ada59caa4b5c35b482d60b89066b9672a82d775cb36e591ccabcd70a6d29e55b9ae118a4e6b8bbc9f7f473e9566bad49829b4ff95466b872e87e4cff96732b051e8210c14860dd305e9827743fba546b055f9d1ae3ee67832aa35c5ed46c8e1f7329d592cac195a0e450522825fc11de0c1f23e583b8c162650ab073387fb4126208a506cd822ec170e0bc718f88c5d2a7571ff125958bc44195a097f16178e3cc1dd609eb067983bcc1a960ccb04658288c3fb217af3a558307c9aa608ef0fbc83b8cf556099304f19a54ccc797aab85338399c12ce0e9b06cd85e6c1df617fb183e82be4126208a504825d2ae16260d650fcc82ee411f60afb074d85e6c14ce6512a855c3004e91209930fc48299c14e20c9d074d82aec2f0e1fc72a9c87cb413020bb4a595dc4f41d1d732bb19594cae3ee62ddab195c39743f260b2325e58224c6c8e702b0fb99118c3f4608630531820f43ea63df933b48299c1cce096706c783a6c1b36179b1788832b41af608070fd385fec178e0b7f0491960ac1446086f20418387c9aa60aef158a820e460fa09313784560ae148a0e1f204198602e0571f932815c5f143f8a0d5f21d45ff2e3ffe0eff06ff82e7c2efe5a930bda94f2a8f970e450522823bcbbd20c1ea5e5d76ccb39609bea9e5c7ffc1dfe0dff0bbf9bb2c117d6dcb8fbf833fcbb6575cb8fff82e7c18be0d5f2ed95e72e2ef22166ace5c7e4c3ffe6ecb04e98375c1bee0dff0bc6831a489116ecb8fff92e2c95960ac5054b832dc1b3e5cb32b045ab2e118a4f4aa565c7ffcf99609d704fb9d2cc13fd7ccb8fff9532c11ae08f72d5982bfaa9971779073c9232a89971f930b938239c8f622ba0a465c3004ee961f610470823141b220adb0bcd9912a9e9708933d595dd2e3ffe7f8b30a5835dc16ee17cf05cf8377c8096179b059d8239c118a08931deb90ecc1b063d35143a9a52c191e0c8d27855a52ea2d217f105f89d1a4f8d1614baed983a2418d21f730462839746c6e2dc90bcd85c9c11ce2ba1042e8360c6e620cf5057a8bd2414ce0bd90bec83a6c2ffa0d7d19175912e1cba0a7b052383a9ccf620cf5057a82f64146a57b0a025c2e6cb7157f8b8fff87f9c192e0d57221e972cc781e7a890ffe964cab7170a470753936ca97171fff044690e2c2f1a0b76a1c5c7ffc11264d8b0bc682d5a9b171fff32c585e34173d658b8bc687ffc15fe09ff06ab835dc2f9e0d9f06ef823143ffe0d8d0bdf839e4de160c8f0fd485de4bb265593324583254132a4b933fe285fc417e2179b3645c2e6c3f760a7b0753921a2c9170c01143a8f4d4436a17f105f885e6c10620adb05a0836c4be1775f50fc45bc2e2ee24f0b8fc987ffcb1e60d830bbc9764cca426a0b20858ef5c436a179b056d9542c148a0e45040f90ff43edd550b8fc987ffc9de6302f2d0587dbc83ca0b9306c98238c75e9410b8fff8239c19ce53c50bcd8216c1d4e36e910a687dbcb41766f331055a82e3ffe1fe51b579202cb749620bac05820546ce20e1b058d833cc17e61f4b0ba58288c3fb24b2cac05c7ffc8016480b9deb8239c2f367fa91cfa5002e6d6a287510da85e6c15b608e727798c0bc174a5df30bb282d943f123d8305c98364c7e9a09851aba577ce3ffe081f2cf98b0bc17d60bf305158840457a959f3851282c543f96082b067983bcc1a9608cb2d7e85fa4acc94ef3861283c548dca5ea4b379c7ffc1ad6176b0679837cc3e960a8b05a58346c5e223671051182ebcff52179b04738ef5c50ea7df127d9563ce91a60945126699ecc92a6390907018300c1ad60b6b0bb587dac19e60ef306f982fcc1c160d0b0fa583b2c3f96086b0bf585e2c2f560c1b054582d2c1a360acb06d58bc44ace60ef9051187fc43fb208c33d1e970c41dca0f091d8782744724156738fff87dbcb5f26f0d051182ab41002) (ReplayFast.packedGroup 6 0xa2906d895bd455b543e78600831a4b3ce0e410fb0823841bae1779046287dcc55b559e7a8f385c7c127e0d3f24d95479e3f26502b0462839743f267ae704d187e8c10c6676924738363af5cf0e7923fd56b9e10021fff0780825843fce0e17064b8265c1cae0d570fab83b5c8ff60c79053c82c5ca28e563d0bcb5239e3ffe576706cb826dc2e9e0edf06ef87f7c1c7e0e79247d55d9e118a0e790fff93b4cface636705c18235c11ee49a6b1b3d79ec3ffa5d66beb3c7dfcd60d5d67860087ffca2ce0d4104a88354416a20a89074482ddc19ee0df721c35459e3ffe5e67077f87dccaf4d5e678fc987ffcaf4e0873042a87dcc16e6097306ff82d5c173e0bdf0be985d9c11ce0ce7074d85e6c10b6087b05cd83a9ca79617b51df88340c1ad6176b0679837ccfbfa1fcb054582ebc5e2253c520b455e9e11260c010fff93c9c111a65a706a0825441aa20b51054483a2413120b77047b833dc1bee5386b2d3c7ffca14e6b0730d38235c934f085f05ff92b4c15fd61a78fff979ec3ffa0aa333538362416ae0dd7356559a9e3ffe48a706ff82e7c17be4f070bda8efc41a060c7506b585dac11d60cf306f987fcc1a161fcb054585fcc5e224a86a453d1fec151a4306a853c39743f260e3d06e98335c151a565aa793c39743f261fff2863828f41c7a0b8304218290c1ba60bd3066b833dc3fba0eff26dd979ec3ffa4927178882a2c1be6176b1df89596a924f53eb055f8efc41406080306b582dac2ed61f6b0475833cc1de60df305f987fcc1a161f4b0fe5824ac2fd6089b0bc585eac18360a8b05a58346c1b5617f315889cb1c18d2177905c687efca8c6097f21e383914148a08ef060f82c4c1b260a6704b383a6c2f36093b047d82a1cba42390ea1e3d5b1c17260a6704b38359c1d36179b042d82a6c16b60adb073d82f64ef660c1f05899d2ac6d320a59285583a4411120c90ab63c398c1dc608ef051185ebce9566303060f5cb1e18d217791ded82e4c1b260e6324639544c12fe0b13060f83b8c6dde08ef318187efa918f0e450771823baa18f0e5d0fc987ffcd60e6f87069e87e8c10c60c6304e98375c1bee0bff06ee837fc7bf25e7b05338399c1ace1ffd074d8366c10b60a9b049d87f1c170e0bc7073d8e104c28e51478bda9672ac28f0c0104df8efc410060d6b05b585dac3ed608eb067983bcc1be60bf30ff985de41a16092b0bd58306c15160dab0bf992604d91217d9063f97324a8c60b7f05a6823343fda099d041087e24a6720b2cb7c3c30043ffe5d8706a0825441aa20b51054483a2416ee08f729c3d79ec3ffa4387be839f61eb39617b6aec3c7ffcae0e0aff05ab82e7c17be5e7b0ffe93c1c2f6a3bf10681835ac2ed608eb0679837cc3fe60d0b0fe582a2c1a3617f317888d9c456224a878fff85de4fbfa0baf28439544c14fe3b333ff485e6c14ce0d67047383a6c10b678e90653839ec82d150878fff83914148a1f6f040f9079489e14f078fff9672c117d5707860091fec1c821f6104709ad4ad60f1fff04ab825dc2efe0cff23fd50c1ebdd609bebe83c5ed4112608031df8835ac16d6176b0fb5823ac3ee608c5067983bcc1be60bf30ff98342c125617ab060d82a2c1b5617f33bfd8ac445e22086d21038223418d2177932035081e18d21779320399764171a0a772a31821dac80f5ffb0722829141a6e173732fd9c5042f360a8704739434c99a55ffbaa89829dc6ece44cabbfdc5f5c10d2176d37a951fee3f2661fb0fb6823b413be1f730462821b4abf60d270b9383a6c2f360ca73449557ee18d2179cb2fdc39741a4e1727074d85e6c194e09672b3c9ddc2c3f70801277d82a04169e6efba70d9dc6a9df70a5d297d82b7412be093f0fb98231418d2177904369e24aa5f70801247d83c04192e0997327d85e5c1ada178d3565593ee2f6a08c5063485de414464d12a47dd43ec10be4ad2a87dc7e4c95a617c50fe2822dc163e171f2f3d87ff4c2f6517b1df8835ac2ed608eb046287dcc19e60df30ff98342c151617f317888ac4418d243a90bbc822b414aa653321f2827baa2f7636b044f585ee1c1e08690fb98fc7abcf74e7b048b95baa9cf70c010fff9c4ec10e60e73070a8d9c41c360d1b0679837cc1c96092b04f985dac97760d41074482624186e0b77067b837dc18d2407b0456835b4cea249eaa03dd7eecdd9617b6afddc5ed4cea2177904629134c195a0a771dad85e6ccbb244caa5ddda2ec2f6a67d533a8822b4c5760c693cdd936ee3f260dd305e987d5c3eee4932bcddda6ec5f5e7a88b4ddc7e4cfd764ebb07698274c1dee4932bf5dc3adc2e3e09df351953aeecd7608b7073b9d54acd771f93255d9a8cc3eda08ed2c6d52aee3f2617c50fe290ea2c5771fff077f837fc1aae0d7705cf82f7c2efe08c50fff939ac151a7cd2b45dc7ffcc1760bdf2f35822fac1770c69279d82d3c1b9e0c2f3b8d53cee96760c9704cb8395c3eae0ed70bcb835b49ae14b3b872e9f4ec1c7a1f7724b582afafa77553b269d87eb493d54d3ba0b5834fcd3d5553b845b83adc1cee0ef705db835b42f1a42e8b89dc20043ffe723b044082144116e0eb7073b835dc3eee0ef72d1d97b6c176d5a3b8bda8224cde366750b91dc30043ffe43db06a0825441aa21751074482624186e0b77067b837dc18d2596b0bda8224c824208ad0fb993f6c2fae0cc537a953f6e195a0a7723ed82314cbb147db872e9132c2f3617c7061383a9c12ce08c529f450f6e1cba1f930fff92b6c147a0e3d04218290c1ba60bd30fab830bc13ba1fdd077f831a4ddb60abf2f6dc5e34eeb56edba090822b4118a17793bad82234171a1fbf3e66951aa95b71f930fff93d6c3eda08ed06e78277c2efe0cff06349bd6c824208ad0fb99636e2f3a0d270b9383a6c2f360ca7053d8259c118a3c6cb7addb7ac3e7d4f5b84499996aeeb75b5b29ad87f5c1c9e0c2f2ead56d6e10020d01064b87d5cbab5535bb6ad83adc2e3e0c3f2eadc224c88b56d5bafcd9956c3eee089337cd5956e3f261fff04499996c17a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd3f3d735ba5ec52e1fff0436837fc173e0ddf0fff85d64e52e0a6d045f5ca5e3ffe17b5373558a5e3ffe086d077f5f25e1cba1f930fff96b9cd62e0a3d071e824f41ba60bd3066b833dc3fbe17ff077f95d9c1d1e08693b8b95c6c157d77178bda823142ef22f790446839e4e2796b178fff9945c179e0edf0bbf823fcd60e5767063c8223c18d21f4529955945ef22e4517859793b4af22f0c010fff9285c1a820a890744826dc16ee09f706fb95d9c2fae08693ec38224c118a1f733bfd831e489a54a178fff90f9c13fe0dff05ab82e7c1bbe0bdf2bb38323c3f520cc50bbc9764cdfce0c9504ca92e4cff8a17f105f885e6c762a6c8ab7f3c3004436a28751e9a85e6c2fe20bf1056d98454be16) (ReplayFast.packedGroup 2 0x10021fff302b82a0414d20a4f05a78373c2f9e0c2f377d5815e3fe21fff3dcb821441a120817041b835dc3eee0ef73d735ee5e3ffe6d97056282a5c196e099f06cf87e7c14be0e5f25695b65ef92e45170fff9165c10da0b56a2cbc7ffcd32e086d05bb5a65ea32e1f7f073c9ac1aa32f1fff374b82f7c187e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 111, 113, 136, 145, 155, 169, 193, 206, 213, 249] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h84, h90, h111, h113, h136, h145, h155, h169, h193, h206, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b55 b56 b68 b72 b77 b84 b96 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7d307ff41ffa07fc1bfd07a6c0e9817fa1b4d05a601a6e1d4c03fd06a68153025361dfc014d06fe879303937819306934149a05fc19fd809307134189a044c084dc009813fa1f8d07c603c6c3718171a038d0ec606c6f807f07bf40b1a098c018d87a303a340d1a1a8c0a8dc0518391a0c8d02460446c01183e1a0f0d03860d86f077e037e82c3406183a1b068602868243402183c1b838301834341a1afc0a0d808307034181a040c080df800307fd41fea0afc07f505fac07e805fa1cfd06fa02fae19f409f500fa833f07bd60ef406f5027e86bd02bd7823f00bd439ea0cf404f5803f023d401ea1f7c1f75c1ee80eea1b7505ba01bac3ae81aea057504ba07bef81df06df416fa1e740e75819d069d414ea02741c75c18e808ea0875003a0fdac1f680f6a1bb505da01daf0eda06da816d43368136b00da0f5a83ad40d6806fb86ad02ad4056a1d7c1cb5832d012d4116a00b41f35fc1af81e6a07350d9a059a80cd61d340d35029a824d004d70f1a02be825f41c680c6b0d1a051a808d43868186bc0868106a00350fea07eac0fa837aa0bd501ea0eeae0dd405d50cea8275005f601d41ed5076a81b506b57c15a805aa1cd5066a026ac11a801aa1f5507aa03aae1e7c0e7d0daa82d500d561d540d5502aa8255005578795039540caa1a540a55819f0095438aa0c540455c10a800aa1f950d3e07cac0f28372a0b95053e013efc38f818fa03950eca06ca81656099401950f4a811f03a57034a043e86a5400f8152b014a0e4a832540928112bc01283e2a0f15068a0fdec1f780f7a05150dde048ae01141e1505de80ef076f60dbc0e150d0a828500857c3828182a0415040a000ac3fc81fca07e50df205f2e03e41de506f28179016f609e401e5037286b902b9780b90739419ca04e408e58039066f43eca0f640765c16c806ca1d6506b202b2c137802ca1e6507320332ff0d3205328099438c818ca04658219001943f4a0fa407a5c3748174a03a500de0f5ec3b481b4a05a504d200d2f0f52075281a941d78354b0552035e80a943948094b822900294357a1f240f2581c906c94164a1d240d25f02920492878941c480c4b0d120512808943848184b810902094004a1fc40abd80af072f41f8a07c41bc5e0bc403c50ee283710171619c409c500e287b103b170362056280b143988197b0662025e822f40178098bf04620fa283d140e88368a0b4587cf075141a8a05440945c02883c8a0f3d03220d22c1488048a0c4502220422f0022039e86cf416780f0b0dc201c2876140b08067b874f02614030a1e840e8581a106a141a7a0a840285f0e420642812140a78110b00420f8281c143608127b804f00c143a0a0d0405058241078f41c7a0104063de0e04060505028081070161a3c0c0502028201028f700020ffc808f43878187b07fc021e81fe4107837f3f800f07f7417f203f81df906fcc0bf033f209f900fc0f7ce0fdc06f9057c873e033e604f808f9007c87de03de781de06de416f207dc1bdd82f700f7406f21d780d79c0af002f20e790eee033cc34f01bba0a79013c0e3cf831e0177408f20878007987ee03ee40f721bb80bb9c077033ba09dd06dc02dcc337003ba1eb9075c035cf065c025c87b741db80dbb0d6e056e80b7439b819bb81370237401ba1f5c0f5d81d706d7416ba035c1d5df8357015743c72095c015d0f2ec1cb80cba1a5d061c021ce08380a5d012e8717000e61fd80fd903ec86f600f678776031741bb205d8045d8217001743db20ed806d9c35b015b202d90e6c066cc09b011b200d90fac07acf86d602d6406b21f9c0f9d8756035640ab209580159c3cb01cb206590d2c052cc04b038b20c5903ce042cf07cc01cc86e743b301b3302cc05ce826640330073b87a603a640d320a981d9d836700a6439320c98059dff04ce00ce8126411303d3a009983a703c640e321b180b19c0d3806321a9d0e8c068cc0a30123201190f0c070cf030c054e8286404303833060c020c8206400303fd383fa00a740fd21be80be980fa077a41bd205e819e9f04f400f487ba4393815d301740e74833a409d011d3803a07da41ed20c9c049d8227002743e3a07681b69e0f1c0b6901b4875a035a6056801690f34839a019a70d340534809a438d018d30234038e821a400d03f53f03d40dd480ea40b5013521ea986c702c74063a0aa802a9c3a381a3a051d0654048ec0950115200a90f940794f0394008e834a43c381c3b04940094818a434501453808a070a41852061c1a1d800a03f240f921bc80bc9f01e40ee4837240b90339304e400e487b241d90143b808701b24359202c81cc9870703074083a0cc8081de08c8001d006487d207fb60f4807490da482d203fb701a40ea481fb41a900a9304a400a48392437d817dbf82920092407da1c481ded06f6c1890089205ed0cf60424e004809ed0fc483e201e2601ec1b890f7682e200e278762036240b120988018987a203a241dda06ec0689c3510151202890e440644c091011121f0907840384f86c202c2406121d080d0981420242402121e080609c3410141202090e040604c081035da080900040ff8f07f803f882bb437e007e301760ef8837c40be033e3827c007c43de20ef006f186bc02bc405e21cf00cf1f813c023c401e21f700f7103b8c36e016e203710eb806b8e0570097100b8879c039c606701a710e76829c009c7871c031c408e20870007181ec06ec417620cec04edc11d8076200ed0fb606d8c1ed80b6219b104d803b6f806c07ac41d6206b01ab186db02db406da0ab01d6dc056039620cb106b602b6c12d802da1e6d07360458f0336005887cc41e6034db0536013680cc43a601a63814c071b418da046c086d824c001b43f5a01301e31fe0e3006310d18828c008c43863061807d6810c41060006387f403f4437a20bd003d18774037440f5a1bac0bade19d003ad04e887b403b4606d01ad10568876b00b470e6806688134411a001a30fa807a881d4436a016a3e0dac1d5106a8816b066b6095001510f288394019470d280528826b404a0035b0f5607568714418a008a3c10a00d5a0f9103c80d56c155837220b9101c80ec8e0d90059104c880ab006461cac1a91065682a407247e0c9004910448802407c441e2303880d8882c4406203a23834401444122201101e11812b038440c221a100a11e02101c11045683040104608100011005687f803f8703f00df082f8407c03bc306f002f08678413c003c3e1ee01f2d077081b806b861ce00ce102708238003870fb007b086d841e580e5b0d9605b080d843ac01ac3c1658065a056100b00f30c0cc034c20a610e960696e052c1c61063081180218600601fa10496804b078b7f07160316868b41f400f421ba182e800e84145a1da00da1c0458385a05a104d000d0c3d401d420c2d03500216f0d50055080a8439401943025004508028410583e4383c801c8436420b2003218748034840a4209200121f0f100710818843440144301100e108308408401043800807f041f8207c01bc182f000f043b820dc005c1e002c19c104e0807007b0606c01ac1056080b00730706600260823043f98018307e60fa083d040e800f9bf0da005a080d043a80379a0d41815002f34079a09401dcdc02803c820e4103200d20c14801b9a02410e200620f02e602208210400801f030ce603c0827343700039b82e000e043b020d80058187b30260403020ecc1e81f0740034081b343500150301400e4086b34190009038220002043e020f00070186c002c0406020acc1d01e0d00050101668240004061e000e010d008280008070e6606668700409981803020004668033410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f409964c7e0c1b7922c98b6487f4c1a760c5b0633493262d360ba69c64c346c536128c9926087b2a61930d050fc948326100216dd042985c043e0216430b6e830f45da2176b0fb582c2419e616f30bd882ec41836081b04918f1c26c93384906d14992610a61f93060d8286c44930cf30b798346c1936093304a94e126576215ea9424c27ec2bf6169b04cd828ec174e0d071ee08eec25713085312d087a241a361f1b067982fcc3c56178b15444c626100216dd0429826042c862cd09344c5d941aa93a898f668297a55130a49060a835524513092314d84f226691208529644c33cc69130d1b12d0492263d6a091d16044a226100236a104c0482263ff217c49f84c2a6c1b36169b05cd8271c3f4e3ec09984c214c12a61e13058d85bcc10352509860087b7461c20b9b06cd8361c128e1747051387d04165a0dbd0b16827d43e192c0986568e9c41a8e20c11ee04a0263f26167d050d85bcc2dd52ff18fff8225c105a17969df8c343442220da299f8c5bcc135523f1845885b227be3170b060d8cf443f2525f18fff830c42c3a0b650499487c610a609231e908dbc6534209529378c5dac7a413af1868a821a255e30cf304f54cbc61836091b067982fcc13161e8b1c78cdb442e1128f18b6e821f43f7a3f718fc98bdc657220da29bb8c5cac2d692771864c85c8276e3091d06768cdc6180230e105cd8366c3e821f1105a88336c3db6169b0fcd82e9c2f8e3f609338c266c17b53a719870832b464e30b9b0ba3489c63d0a1fc49e38c784c2f252c7186798322a68e322610b6d491c610021fc1041085c1415c520718bb2829227f630b6304a94bec62d1a094c9bd8c9b8415b527b185cd8366a77632c010bea4aec62de623b099d8c5ad4141923b18f6582ae27b631e89060a82a5414920bc904994a6c62d86095298d8c23cc19e624b09f58c5b7410a617a30b3b87e4c65a20c1b0679823ca79630ca906aa4b2c613021eb10524492c62dba0c1b1458c57f42f2530b18bc98254c18360cf3068d4dcc62dba164304294ecc613020db105e88292246630853047987bcc19e609f3060d85c6c626317931098c2acc12a53e3184298e0c419e6098b068d8db4412a60b091e18c7a2c17e6091b1218c2acc2f25383184298322c18360b090bc98db441566178b04a982fcc3e3533d18bb1830c247a31f930bde830f25ba30c910b644d7461636095292e8c7f04130139d1840082f44130216b504d0878325da316231da84db463d12166905348292255a30c3304a94cb46100209610bb08260259a316dd0429823cc3de61df30679827cc17e60c1b0b8d82bac52a13b518b6e8214c19161e8b067982fcc2ed60d1b048d8a546187a1f9304918f9461ac609529728c27cc11d536518f6e87df419fa08b29528c28e41af2225186dc87ce278a308f304c04b14613321e990ef2491463dba0b390b01828e260a30d2b04f98586a7f23176b061e4be4612ea090c9bc8c7ce416f12791861e8ee4619e6176a95c8cc8442c3533918609830f2472315f304654f64619e60c1a96c8c306c6b230cf3041549646180608249cc8c314c11463ea098c8c7b6c57c21f9b0b8e8da462f8e0adc9348c78ec2d913a918f548594255230ba104284ca462db6229185cd820ea79231edd06018200c14e524918629828ec1a76169b062d8241c138e0c670bea82b7419ba171d1d7048c463f522ae10bea85c743e0e0add062d87f1a6223090d1088c77ac13e60aaa9708c30f411860da29308c30e41b461f4b1908c27cc3bd52211906085b2278230c530f1d82c1c178e1fa7187085b2419ba1fa90bce85f543e661fd29df0cfb842fa92be186298336c3db6169b0fcd828ec174e17c70b6487f4c2f3a0cdc9f70c7c543fa52ee1856e8e6841a9926e184cd8291a75c30c730fe94ab8618a6179d0fd487f4c2faa0ba70b4d8241a71c30b9b05e34a3862f3a1fd29870c2f1c3f4e3f61960082b725ec30c010f6e87f7c195e1def053f87d041b7a09150fac82bc41626082494b0c30043dba17e90af38275c1b1e0d4f0efc8c90464c30a391130c2e6c10f53c618f4483554195216089230c5b743ffe087d0b9a8de842c3a1f6504994de863d1217c90fe4824ca574317e50b1287d124743173505c64f68610a6092311908368a4b43092304a94e68661420a4694d0c23ac13e6171a90d0c5a6c138d3ea1859987f0a5d4308330fe94da862dba08530b2189482554316dd04298590c64413ca184918dc8259430971044a821a2494308011a0087a22514309f30f794c28613360dc69050c266c2bf53f218b4d82a6c3e8137218b6e8214c2c863d211d608254a4643097304a94f4862dba08530b218ef024a4316dd0429823cc3de61df30679827cc17e609eb0b8d82bac5f8132218b6e8214c13160b8b0bc5833cc13e60bf304f5823ac3e362fc184918254c75823bc18b11830f257831e890fff85c7c14913dc185b4823a42d9135c18bed820ec2d360b9b05d382f1c7d832c01066e4bb063d12085304248254a758309730fa18368a65830cc306d148b061512168905b88d3061a621f409260c5bcc2bd538c185a885b2419b620c18b4d828ea7e830c3d04c082bac17e61df29da0c33cc1836179299a0c30043dba1ed90b0187d0412420b389ca0c230c1b1929418f1482b7262831f83069c485062d360b9b054d820ec3e820b7105444a90611860c3c9920c7e9c580227809e20c30041076087b182085a2412420a389820c30041b36083b0fa0835c4151127818b6d878ec178e338185a88354419ba0add0bd4834a42d9139818b4d82a6a53030b7d051c4c606164a0b83061c4fa0616ca0a2506aa4da0618020d9b041d82a242d120d711e40c24c43e812c818bdd831ec2d361f9b051d830ec2d921e7105444bc062d861f6504dc49c0618021edd06cd821ec2df61dfb0513828e41672160306de825f43f0a0d850498820144c030ad90fa04e8062d920d910fa04c8062fca16950bfc85c125803300106294d00613020a490f79827cc1715300185b985dcc3fa5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2d056e4845616c63f651df287e4a6c2b164f04158f64442492a1586798346c442b1e2304a94f05658022c1585d387e9c18ce169b05cd8316c19b60d9b069d8bb926fcb1f9306428ef96143616f30fe54cf961802086105d087de25bcb0ba106bc4d7961a4a1e250f878323c2c6226a906b8822225dcb0c0106a882d441722179118344cb961a460b0e9172c2a242d122ce586008354416a20ba1051087d0261cb0c011548835427ecb0d2505b182d943e09276584e687e3a76cb08530bc582fcc3e3625a09eb2c307412652d658f6d8f72415b9256586008b004174e1fa70b4d82e6c2fb60d9b0af68e996151216890b388d30244cb0c01054485a242ce23c809232c7ea44b4938658429834941aca1f930bc98355416c616b304a94ee9612e21e710b2788e96191e21250b098b644118925a58629826a4112a0a890bed820ec2d360b9b05d382f1c554b1fd3068e87d72454b21250b098afe4183534a58afe830f2494b095314d0830f2514b16dd0479877cc19e60bf30655827ac15d60a0d06d187ef418793d2586918779a5a4b1f5905bc4d4963dba1e710be283714160617129092c78942c2617929712c7c44169a37b105a84e8962d1a0b4c9512cf0441736083b0544836a413522425866e85f54504b1fc7062d87c1a404b17070fcd87b6a5f8b1edd05468cf143cfa0dbc95e2c36a419b933c58f6e87c3414060a8c96e2c786c3f2535c5854d8366c2d360b9b0bed8271c3c7616891dfc82b724d8b171105a84eb162d12229118704cb1618a60a3b0b1d85a6c1336090704e38781c2faa0cdd0639832525e8b0c53051885a242fb6083b0b4d82e6c174e0b0716d48c3824a8b16d919d4834e2528b1621051c4c51615360d9b0b4d82e6c19b61e3b05a8822442d91324586298366c7e120b9b06ce878ec3f4e30e11cd485b22408b249904004fe1610021f6115024de162f260c1b06798272c1056238585fc85d127b0b0c011c0287d04126222f90b4485f6c2d360a3b14144ba163d12085306d285e7c1ae60d549942c205412a5228584d887f9416892c8584c582e2c19e609f30ba5823ac66f20c389f82c5b0c15712f0584c082ec42c11270584f98ec162e3624b89582c5b7413fa0d589182c2bcc2de60b4a9682c23cc3de61df30679827cc17e609eb0b8d82bac49722e109302c8e4418713a058511830f2540b0d6104c04c8161002098105708b01611e60cf305054901613160a489c02c2a6c1b36169b05cd85f6c3c7630e10b448efe63c5216c895fccd6442e8933f984e487ae247f309cb041582fe4168935f9840087dac19d60aeb0b79857cc17e60c2b05e5877cc13020bf905d882d1245f330e1056e82e6c138e0dc70b7d85a6c13360805051d85cec7f5216c90b9885ca256f30cc3061e4cde62dba0a8317dc4f5e610a6176b0475833cc13e609eb0b8d8248c53623da0973cc28641301367984658dce416113a798fde877f4187932798b6e87a0c19060c3c963cc30043dba17e90ff4828e250f328a10b8d4c1e655e2098a903cc21743eb93fb99a4c8c3825f730983061e4dee617361fa693dcc2e9c3fa53bb98efc85f5257731ef304c04cee618021edd0fff858d43c6a09bd040f87d7c2dbe0bdf0f20878f42e7a3419159c4eae618a616c90bd485e742ca21fd30b8e87a42497308530f3988c825173169b0bdd4c2e610a60cdb0bdd8ef625e731eb104c04dce62be6168a939cc7d641af13b3985ba8260256731df913ec87d5416e62c0105d385e9c10ce0c670b4d8266c3f360c5b066d87d6c11f60ca704bd834ec1aa20b511c1c8f9a42d91383984518592411221f39042887d646fb3172305bc49f6647b22e689decc2d4416720a111b3448f6618a608a3048a87d646ab21649057285f54120e0b070b8387c1c4132169b05cd87e6c18b6167b0fbd82b1c10f609270f6d87f1c1a720a3905a88310c2e320d290b7687ce411ba0b790439821726ab33a590bea8241c2e0e169b0fcd828ec3db636598b6485e441aa13a59982c85e441aa20cdb0b6d85a6c1736167b0fbd821ec54a13059845185b247b320a3b188c85a6c2dda17bb0f1388e6618860d389eccc5b241476163b0b4d8266c2f760bdb0bfd828e43de2168506e249a6618be09ed1e4c4aa6616a237b106a648a6619220d4c9e4ccc9043e1a349985cd8361a49330b610f308c62463620980904cc241c2e0e1f070b4d87e6c18b60a3b0f6d87f1c67013d198b2485e441aa21edb15f087e6c62d131198629828ec1a76169b062d8241c138e0c670bea833742dca2c1986ce87f4a68331df91ff4490662d120a890b188a6a260330dcd100cc7b0c1b453fe984518a9a443d21e710b64828ec2d3617bb0f438789c73d232e911344e7a611461f090f8688ba243d308a31fb485a6c2fb617bb0f1382a2465d30bed1174c310c61d13ce98679827cc1a361deb04a985b0c1b4530e9869c87d645cd13f69851d822ec174e16c91600834547cd2236986298354410d21edb0bce87e6c3fa631698b8385b942fa93e698bc88b9a61a460a2e9b34c306412462f0104a94a9a62c6232698af6889a62d123c6991488c90258d30a9906de4d1a618b616269234c300415360a3b1834c7d04162216c89fd4c30043d3615fb0fa0858841442098499d4c300c3f8923a98f718270c11652da9844e85f54162a1fd29cd4c22743fa529a98f3885b2263531791048a85b2415ca17d49b54c27cc1b5526a9860087b7411460d9b041d821ec3bf609270fa08326412620b391228828e411120c430f628eca612fa17849594c300415a216d10644877e410760b9b0b6d82d4252531ea514b04c4a62fb6169b05fd4f8a618022c810544828e42fb60c991f904c8a66b820a889114c57ac2de609ab06b5878743f1938299228836f250530b1d0b644c0a63d6a091d1244832c44a1137c998888368a4f930b3912288210c1b7933c984f685ed43e193dc98fcd85f1a5b930d7d06de4d7263e3a319092e4c2b6415320a3894e4c3004174e1fa70b4d82e6c19b60d9b05a88ab263e22) (ReplayFast.packedGroup 6 0x212d0b0d8292412a60c8f0bc987ca43fc609150b648c4642c9d218384298346c12a60cb31e4185f5455070be5048a884b4191d3c8386298241c3e0e169b062d82e9c3f8e1fd31f81c347415b92f03924885b242e2a231112124ac0e3cca23029981c86f418012303907e8313c6322091d056e8271c2d360a3b17724840e2d960cb9050882d426c071f5905e24980e7f3a3e7d0f2e8fff4161e1fcd06278214c41fa1ec30fb28368c591209ea9ffecfdf418021fcd06278e3f42d360a3b057d82fec104e16c90bc88c3f42faa0d07058385c1c13360b9b0fcd8356c10f61edb165e829446fba24dd0b1087a4271fb09070bea8c3f63cca20fd8f618d9227efb0c5305f282d542e2a1f15048a85b24191e0a3b069d85a6c18b60a67063387f4c1066232c9f3ec300465ca235505cd8366c10f616fb0ffd8289c777a17150b64828ec2d360cdb06a882d441722097914a287d02777b0c01165e88cf419ca1e651b2487b0c189e36bd0b4d8336c437b0d5105a882e44559136bd851d859ec3ef616c90f9c85e44797b08230bbc4b2f63dba1f0f0ffc8845419da164f10668323c3eb20a39069c82f14567b0b7d0601836f2467b0c010f6e85f5450920907058385c1c2d360b9b0fcd82a6c14760827043d87b6c2d920d5105a8836443e82162105108914416721f851feec25f41b792fdd9828835526fbb1edd0629833942e3224dd0b8a87c54122a16c9051d878ec1a76169b05cd8316c2f7609fb0b7d8289c18ce2451040287f4c1b7a1ee306c2493763dba17d514248241c160e169b05cd82bec104e087b051c8914416721f5906de820144abb097d06c24e5763d120c1b1978833cc2fa22404972ec214c12a60d1b058d833cc2de61e2b0b15878541aa9345d982e87b7248bb1e0b0fa587f6415c1305d843d8289c4f913f9d84f689d925f3b0c0106a889b1417221f4095cec5c542f2217d51012835425b3b0a730fe94d6763fc6095292cecaa74572a319c94cec27943fa5319d8efc8867665ca15ed1a164ba7613d60c1b06d1830cc3f252a9d8b248dc741baa2c0105d387e9c2d360b9b0bed8366c421a0d5d178ecbfd465c9371d8efc8ec724e3b09eb06d14ec76463a32e4958ec7e9c663b39a9187048c764a3a15ed1bf682be450d9251d8b588ffd46039291d854d8366c2d360b9b04838c3844c3b0b290bea4e87619e609f30af98346c3bd61e1b06d187e4c2f26281d85598ab42603b15ed1ff6480762e7617289ff6cc3b44fda37ed8b668d4324fdb0af906298f9b43e1e21151db685f542c520b290af287b942d1217db041d85a6c17360ddb0b3d87dec174e0bc70f9c87f4c645a1f5d04398b4942be130ed848382c1c2d360b9b054d820ec42193b6d842982f94122a0c8f109682d1419e60c2b060d85bcc2f260b1b10984f9b618a61631057285a242fb61fdb041d85a6c13360b9b05d38599c160e29ac9436c314c151217db0fed820ec2d36099b05cd82bec17f60ba70b3382c1c178e3ead05728a6b62faa20ad0f8a8ba827d5b0c530f8787fe4422a20ad05aa82ca42bca322d0fae87f4c2c9e17b3106685f14191d20ad862985f5417ca1f15048a87f4c191e089d1196c84b419e609eb060d8368c3f26174304b1822ca425b085304158346c2e8a262d84098254a745b1ecb12608368a645b0c5305948579458321f5c9a16cba344c9a1f0f108a88d34151217db0fed820ec2d36099b05cd828ec15f60bfb04d38301c160e0bc70b6487fe42e2a17d511668593c173a1f5d068e822e43bc922cd842982ab4419a0c8f0be28d49417c60cb318584833610a6161310928306c19e6082b068d8ca142e89234d860085ac47fea3ba50b64828ec3c76169b05cd85f6c1b3634c10b444993618023f8d0b588ffd4774a16c9051d878ec2d360b9b0bed8366c790216889fc6c314c151217db041d85a6c17360a3b045d82e9c160e16c90b8a85f542dca1fd30bce8fa362f2208689746c34943c4a1f0f064787d6478820915164082e6c3c761e7b067d82c1c2d9217d50f388a9443f223e289386c2e6c3c753b0d85f282454454a0c8e9186c34943e1e0ae51bea4d436721a2b951d064e4362c9238051e348843618020a890b448ffd414621f409d06c300478220b9b06cd820ec151216891ffa87d0412621f0f06928e1527feb0d711f4a4bfd618a625d50b248fbd43cda21f50bed820ec2d360b9b05d382c1c61c22c011f3a487d63c6216889f7acf05418a639b50f87834947eea35950af682a242fb6083b0b4d82e6c174e0b071f3a8c3827eeb26751fda857b418020c531c0282a243e8217db041d828c42d360b9b1d6282e9c160e3e7585948227477c136758f8a85f524ceb0c01062987bb4648a1f41051885a24758a17db1ae0822742d360d9d13dc4fed6180215ed1c0287d04146216891d6285f6c1652169b17a28376c2be139b58b1882b946faa3e35145a85ac4456a17d5058382e6c10763354915ac2f94122a0c8f1ec282d143dda3614945ac314c6aaa088905cd85f6c3fb61f3b058387e9c2d36099b0bea82bec3e2a09150fe982014113a3fa90b944f8d618a63595044485f6c1076169b05cd82b1c174e0b0705e385f543e2a1fd3044e8237415ba1eed042e4df563c4a0c8f048a85f54160e0b9b041d8da0417da35e492eacae54792a2c5511aa82e6c1b36083b13aa8965417221eed06a88593c19b621550b4d87894147608bb05d38323c2d92091506b888da24eab0c010fa0824c466ab15ed0b4448d562db61e3b1b2c4b5562f2216c89aaac30041b36083b0fa0824c4111121559d4a82e441aa20cdb0b4d828ec11760ba70b6485c5446d12c558f87834942bda385586008f04417360d9b041d82a242d120d311aca87d02572b2c0106338316c1a7625650b644d65616e2269492cacf0441736083b1b4082a247d2b0c8f05b8878944d2b164f1d4ac5ac41ae223a4994ac5f542dca1fd29e4ac30043cda3c1105cd8366c10760d87054485a2469820c010b388318416e216c90b27828ec12da169b0fc78271c3e1a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf3047587c6c68773e51061e490ee3d1208531b988956c14a63d5b0fb782abc59b60cf304c585dac6da23adb050d8586c2de609f30fe5834ac12ca170506aa85f442c2a0a489d6dc5b743f2617930bb185f8c18792cdb8b6e8214c3c560c1b0fc985e4c2ec616b30bf1830f411d609f305c58db4446b7096506aa4f56e102a08131da0884b24ab716dd04298b66c19e608f30bb58346c12a621150557826bc7a6608e51d02820043d120d630fa187e4c50122649050d8a3c4131a0bc90b798cbc43e5632d10f60832d25b3716dd04298322c2f961e2b04f585fac18361f930bc98258c52360d63108a858cc75260aaf04d785b3449622125061e87ebc11d60ced04f982e2c6da20d5504a282424139a1ecd06e882ebc491217ae948dc7a2410a60953058d85c6c3e3616f304f982fcc18561ef306e5823ac2f1636d112f58deac14922beb05578feac1aca17d119008355257d726890bf2825145dd609090be887f3a4bd716dd0bc78223c151e21eb8bb18284c18792eeb840087a242dba37ab052487b247f56212505098e5ac1aaa0945048482c24158217d1057187ebc1b5e09af0bde826041b461f210b668edc43d9a17ae9cb5c7a242dba3ed306e4836bc135e1709061e8cb442f7a0baf06d1827b4105a27810f6682e6c2f5e0d9b18c88cc0a7f572e5d06b282aba6f5716dd114287dbc155e17631a5248eae10021e890b6e8214c3dd215e90ef482fa42dce0ad705c787d3c1202170105ee8e4cc3d9220ab045282a94191e1f0f1e9988454789520ab97d98bcaa7e57089d04594bcae10a6324b0f8782be46b963e4b1ce5879942bca1ee51d158254c1a360cf3068585b2c19720ab90f618344274570c53065987f4c2f4e1fa704338266c17361f9b047d8329c12f61f391de58323c54963d329de5c7b7411461f59171982de43c0617229ae5c2c3c12ca340a9ce5c7b7410a63e4b0bea8241c160e169b05cd82bec17f60827043d87fe44e9609531279833cc7a660c8f0fac8b8cc14722b3d069c49d2e3d120d1b058d87c6c19e616f305f98306c1856178b0bc98292417c630229f25c7a2410a609151d058e12c191d2a4b86798f02a64970ae5057c89e2a78970cf3060d85e4c1026384b84a982c6c3e3616f305f9830ac2f16253293c5c30043d1208531c058d02c161e270b04a98346c16361f1b067985bcc17e61e2b060d830ac2f1617931b688292417c60d55114282f94191e17d5126e87d64120e1719064c8b1ca4e171e891d0585f54120e169b054d82fec49e60cf304c58f4cc6da20a490647858543eb22fdd1b794e82e5fe6091506798323c78170c1b1605c204c2f25340b9db28db445711380b854a8a3cc4fe62ff30679893ca5fe72a831e4482c3a4fe717d5048385a6c2cf61f7b1279833cc425a3c89064782c3c3eb208b90f9c8208c16f136f3860085e4c17c61fe304128593c15e21f41064c8937249e70853060d890c251e70c010f448214c12a60d1b058d87c6c19e616f305f98306c1856178b0bc98292411720be311428323c66120d2305878ec343eb224dd0bea83264120e2c738b4d82a6c2cf61f7b05fd87d043e722de504124bece106621150f8782b943eca1e890f6e8314c15f2333306478b14c19e6098b1b688292456660d5505f2830542faa0b0f048387d642d36167b0fbd8209c174e1fd3126e85c6415321f3906de82c8c16f12b339529824aa66673d3306798b14a7a671e8904c5820ac4a67228505244e4ce15f22a329499c314c160e1fa714ce85f525c6716fb0ffd87fe417893a33848385f52546708531d298d94c5ba61795054a8cf4c19e628d304a987c6c114a0aa505f98323c3e1e178b1f694cf4e10a60d1b1a698254a5ba72f5304298254c51a60cf31c69820547ea53ed38f4482a541aca212d0524833cc13620c8b060d8c324121134d39469833cc71a7212d1fa94a34e1836179304098fd4e114a0c8e97a9c7a241a360b1b0f8d833cc2de60bf30be5830ac2f1608a505528323c3e1e22851f29c5c142fa20a489b29c8454154a1f0e9d29cd14c65c92a538b7987b2c7e0922538fe9822542fa92c538b658fc1268a7167913018814a70a709f30b0d890c260a724e304294814e792608331b498f04457c20b9b06cd85b0c6b261ecd19818313a6b272a9306d1877ac13e6161b0fc98214c186636489b49c5b34552625429d49cba7410a52a938429878cc2c663f709e49c7a2445c61e65054a8eb8c2d9a371306798262c550626129b89c7a2410a60c1b0fc985e4c1566096305f18254c16361f1b0b7982fcc1856081b0bc58b04c4c2717d5048385a6c147616c90f94881c258271e890b8a8ec34122a3f7d1db685b242c9e1e13062e85ac41476163b0f1d88a142d36099b05cd8292413f608c70b7d8359418da08050f87878b417093ae397818313c3d9a22429171c214c68c62f631b688938e1316178b067982fcc18361f1b18984bd8e65861e8904298bc0c189e366310c1833cc19161e2b060d82c241aaa17930654825142d662e5c9b31cc50c1b9a245d104c827cc2faa0d2b05f28355268c71edd04298314c11460b5519618f044173616fb0ffd8df0c6da2252306798346c12a60cb31d9187c3c19ca16e50fe982e9c2f4e0867063385a6c13361f9b062d8271c11f60ca704bd834ec19ba1f390b6485ea45e47177906bc8340c2e453b238f4488b0c1a3a0add04e385a6c147637429291c7a2410a617cb0f158306c1aaa17930b5982f8c12a60b1b0b79830ac7f861f0f0ffc85c142fa20a491811c8a146c060c8e9fe1c5b9457c221029be1c214c1316178b067982fcc18361f1b0bc98254c17c608130ff18323c2c9e1f5905e2820943ff20cf1188c85b22658716cd1ca148b0e3d12085306298262c1a360953065987f4c18ce0c5b069d8dd0e2d921f29052485f442e0a1fcb0b79824ac1436386492a1c5b0c6c913943907e87f34189d31439e0882e6c1b362b0317818313c41fa0a950fb28890e3d1208530f61825942eca0da30f87827ac3bd60cf304f98262c1a36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3faf93d7822943edd37af8be3833724f5f2e2f175787e4c1836161b0679827cc1a960d2b0bec83564154a17e511ad826ba5d5f17d91e574dabe66060adb18c88266c3e3a0c91100e4f2be154a09af05b18d4bc2fca372f0bc98586c13e60d2b11ad4dcbe10a6081306a28254c1a360cf30645878ac482d352f842983564502e0b4b0bc985bcc102635d09717c214c19f216f906ac8a05c16960aa50fc985e4c2de609af040982c6c7f61302f9e6787e4c18360cf304c58352c7b9d3bcf840087a243ea208d104844f73e2dba3acf05fe8a73a4b9f09b1103883552539f17d917678db441a4628169767c20041a020d2306ac4eb3e10021e890fa88334448cd3ccf840087a2410a60963057c8f0dc661e1f510468833443f1216d7069b87edc591e0bd70f9287f5c2f320859134783424121208e104ca85e543e6e082d1f47833cc2d9609eb060d85e4c424a08130b5b85bb4671e095306198ae1c11d609f3056585ce41571338f8b6e85c6c13e608eb061e82ef42f7a0da318148863e3d9a0cb69f47c20ac6c6e08130fa249a3e19161e8b067982fcc6c6e091b16054b23e10a60b63187385c142f2a0909064587a2c19e60bf30bb58346c12363c469987ce3dc6e62080118fb8e7dc4fee260f1b6882e2c590a09f3055082d845771260f84008f03c15421ea11b3c830e2781f080117fb833cc2e96318105b088114130223050bac4bfde1a9637f7869185d624fef08010b6e87ff463620c590bc9826043c360b6113024e7de102e1f250bf34c7de100216dd05b185d8c6cce3181055082ff42dba0c3d0fb585bcc169621f10bac4e3de3f3208591b988dddc16c630e71f8b4ddde10021e89123b826542f2a166905348b9dc19e6174b18c082d84494209e10ef08d1da5cef09cb04158d8dc17f208130bc987d143c36080913024d1de2d960cb8923bc20043d1216dd04298d2dc13c21de10b00826245d6e179306a28204c3c8a363706798322c3c56090906aa8f7c42c6624a4975bc5b7418360a1b067985bcc2ed61ecb061e85ef42d7134b7840089cdc2f260c1b0f0d833cc2be608f304658c8da4e6f080104298351410261e451b1b833cc19161e2b05848355416c2163304c08b8de50f209529b1bc5b7410a6176b068d8d0ea646f098105b08c602786f2d571cd38fb9c50ce30370552829ba606f16dd11eb8db4413160cf3060d85e4c3ffa08131b1d48f5e2dba22d70ffe8351410260d2304008214c57ce0d6304a98f8c416360aa10b7982d2c1ab122d78b6e85e4c1836161b0679827cc131609cb0415834ac17f22b570bf282ff4502d2b578f44835543e8a09b110384b55e2dba085305b185d8c6e6230e71f8b8ce5c50ae1ffd0bc98306c2c363ae70679827cc1a360d2b04a98285446b52857840085b74187a1f6b0b7982d2c12b20b59055088322672f08010b6e85e54612e3c9706798306c2f261ffd061e87dac11d616f304f982d2c17160b5906808db42792f080104c58352c6da20d01137887962612f08011d0b87a227e2f08010f448214c628e0953040a8204c2f260c1b050d8586c19e616f304f98262c3d960d2b04b283554642e3a178fa8833442e093217840087a246da209e10ef0832e2482f0d55068282422502f0801060d8246c19e60bf306a587a2c71ce0d5895f3c20042dba1ffd06a2830f42ed61f6b067985bcc19160b4b1b734fb9e114a0aa505574db9e1ab20aa105844eb9e10020c1b048d833cc17e60d4b0f458796471cf0aa10f5082c2261cf08530be587f2c19e616f30bb58346c14363c4699b3c20043d1230670b40833443f6e34671433822943fae3d5b18a38bb026ccf08530ba58232c19e615f30bb58346c3c363c469a33c845450cd24679bf28a19a70cf17631bf24a19e154a0bd69833c20043d1223870540827842bc20be1042b858041a02098905c48891c534e39a7855285f9a534f16dd042987ffc488e344718a38e51c14a6211505b182d943f260c1b050d8586c3c36091b067985bcc13e615f305f9820ac115617ab05b585dac3e161fcb0f95826ac1ad60c9b0695877ac121616ab0f4582a144d8e1e9512138584c1426099d1ae3830f2484f16dd0fff833143f6217f104ce8d71c187a1ea312f887b342dba0b8d0efe82434156935c78b6e827743e8628091324897c42e6a098d067a82b324d8f2cc70fa18eb045012264904c6897c2598f16dd061e8284c6a8e0d55062282c24768e0da312f88373415c13b478b6e82b0c2d6a16a30efe8283415c1354784ca82fc419893947910a8214a528f0c23061e4c51e2dba0d1b0b8d833cc13e60c1b047587e4c43d617929123c2294102d3c479d6d8254a588f21a1051d4d11e2df21fd89223c214c2e9608cb0679857cc1a361e1b1bc3c7e4c4e7617929dc3c84ec10012b878b6e8358c694923878b6e8214c2fb208a505528c4ec6e6220870557826bc17f209cb06e582f2c19e609f30af98306c2e360ceb0fc985e4c142608131a1d4821e3d1232bb1b688f81c2c0a0a0506b287e4c14920c1b048d833cc17e609cb0f4585fe4136209089f03ca01c540e0813040a8ecec2f252a078fb785fe413960bcb0679857cc18360ceb1d6d4a01e10a623fb0bfc8272c1b960cf304f98306c2e363fb10fc948fee10021e890b6e8214c7d760cf304798212c1056176b068d8254c10660b630fc98286c2c361e1b048d85bcc13e615f305f987c2c3f960d6b064d834ac121616ab0f4582a142fa21fd1052487f9413623e81066282c2417c6161305098d1ec106a0c350f8082b84141a0dcd04d1897c268f708010b6e8260465a20c3d045087d0c2d5226490b4e83074104629bb0b4d8271c11ba1f5d0676820b4187d29bb862982e9c12ce2d9c9f5dc322c18361f930bc9824142c8a0908995dc214c13160b8b0bc5833cc13e60bf3060d8372c3e361f930bc985fe44e770b6313164ecee2c3609f3069582be41aa93d3b992282e747e11353b8f6d8af843f360d1d1b484c4ee15f2243a909dc2f4418520cc10b844d8ee2dba085305c585e2c13e6) (ReplayFast.packedGroup 6 0x16b4a2b0c214ca4c24e6105298bc7c1986085306d18e14c3bd57e618f4487ffc10521e1ca730c5b7410a609531d49833cc2ed63637061e87e4c57223ac0a930c5b741a36171b0679827cc13d60c1b047588f441b456461852a83654854279a0ac30c33042d8209b8a430c9e0445220a88a830c30f477220caaa030c5b7410a66ba1061e87dac11d616f304f98206c2e361e1322d05ae862dba1f430bde8cc243d2563a18429832ac2d560cf30af98346c3c360953055987a4a8b432ad10f495e686100272a1066085b0414460d2327508368c2bd616f33750c7b2c13714ea18b6e8ade42ed608eb0679827cc2d960acb0b9c832e2e5437ca12950c32ac89820aaaa150d228465a17ca184009d8842f9e1dff0bff8343c2bda7721050685a84130248a1847987bcc3be60cf304f982fcc13d6171b057594502ee4308010ffa9a484aa425d210b5a826fc2e561fcd048e8cdc419e61f211e285748610a60ac32690c288cea431e232960554862dba652186d19148613d60cf32c90c5dac74096921840085b7413ba17351452826fc13021fcd048e87c8466e17621840083494164a69c10679823cc1996176b068d826042d42742105065f086984216b5058c883f2984367c10b6e5d0862dba6fc11e908248c6e423c890fde829f42bd616f30f65835ac1936246117805bf062dba17390511830f4cf831fbd053e8d922f7830c010f6e85a242fb61fdb041d85a6c13360b9b054d8209c14b60c07058387d041b7a17d5162885c82d38308010b6e8214c1416172b04f585fac18360ce106d185a84141a1fbd0b5a82b0c15c61e930559857f4a58370c104a958b062dba0d0d1d3c82432b9830c3d06118254a998317250f1285bdaa9830c1b0b0d9130619e609f30bb58346c3bd65140b860c5b741a36171b0679827cc13d608eb170853d063dba08a30bce85ea452661f39179156d063c4a1792b5a0c7b7418a60c630b3187cb2c6831edd21a0c36f41b322450aea0c30043dba1f2d0b96833f4d28217290f10821342ce96941862985ccc15ca1de2a8a0c5b7410a61e2305118254c75820c3ca720c7eac18d624eeab20cc3841a3a1fd2a320c30041b36083b1d325a90688820952a520ca5042d1172418514834a42d120add1c70820eab8831ea506875b10659ca0a88a620c7aa42d91744185148d07aa883169b066d8b39288830ac306d15e10644d20a890b148b394e0830c530f6d8af843f361f331b4857e0615360a3b1d0053e061672347105a855e062eda096d0ffb51e0616623268bdc0c20d4186a0a0cb5c0c304c6c6d4b818b6e87b0c6c920da3063e9f6064f2209eaaec0c5b7410a617a30fd182ffc17260d7317b85e60610021e8904dc82ae413c21738a8c0c271c73023f9ea0c0c58ec5dc97e8199208826449fe0b9b06cd821ec128e174705138314c80024d010fe987c542faa50812c408371c2f8e099b0fcd8301c3db61de5049482d42b1030add066e82ca42f3a6000a840cf46415ca16c915f0828ec62320b510b4d858b412b609c7056e830043dba091d0f4887e0414421e210b10822b42bc63828a680c300418a65601163c8fe7c15ba1f331acf822742faa0a3b0b4d8256c19b60d5105a8825e4528a1e90ab00c5c7415ba09c70be385a6c3f360a3b0f6d8354416a2179116e85f00618021edd045187d5416e62c010bd38b05413361fe9040c87cf411f60ca71bec5800652fe16c8a000ccffc58f23f9f17ce82b7419b620c11acf4cffe18a61fd30f8a85f543dca2be1163c8be7253ff0b9b043d8b1e243ff0c530fe987c541b3a17d5066e87b94138e2be10b4d8354414762d54927fc2e9c18ce169b062d8336c138e0d3b19c04ddfe2dba0c1b0b0d8adfe19e609f30bb5877ac5aff0da304618e8124aff09ed069f4e5fe13da0bf694bfc28ec3bca169b04034f9fe13da085e973fc5b7464fe1f930bc985d8c6721327f903f85b7244ff09ed061f4f1fe102609b106c982424120a1f44943fc5b7475b6207f8b418220c18792fbf9de78235a6f7f1e890429835546b7e0953040a858542ff23e529adfc2d8c7eca0d93052285fe2637f17bb163c486fe10a60d231f8f8294c10660b6505b187e4c18360a1b0b0d833cc2de609f3066585dac16161ecb064d877ac667e0ac30f668368a667f313f0ef385ce45a7f16c30f5c82ae43c3237a106884c4fe180216dd0f6e8288c187a0bbd0fa18eb044c9209cd060e8ff7c2c6a0935058b8597c2e7231df154c4ff7e43be0a97041f85ce453be0cdb0f6d85a6c3f360ba70be38b00413da0adc94efc2d4463bf0a110f5c4877e513e0b9b06cd8f37c16a23303050887b9c2e721eb89e6fc314c11460cdb056d87b6c2d36099b0fcd828ec3f0e0ba706038291c2e4e17070be385a3458021fd3046e87c542f3a17d50b648897c3dca1fc305a64997e18021edd0b1a878d44d31225f8548832443bc92c5f84f982e2c6da1245f84008cbc41612395d0fe88bce27f3f09c70be385a6c3f360a3b0f6d8bb92673f1eb5048e825327b3f09c7056e4b67e2ec62f1e9acfc314c113a1f3315ce85b22633f15e51f954867e10a62f1f0bb187e4c1836161b0679827cc13160d1b06958db4412a61eb311ad4a27e2db62355104fc324416a13f1f9b0f8bc7e2dba08531c8f8254c1a36171b0679827cc183608eb128fcd2942f25391f8b6e8214c18460ab3061e897bc2f25361f842985d8c3f262a15060d4c87e11320dbc910fc214c2ed60d1b1e234d07e3c522d6505a84e07e100216dd0af482fa45e3a0bce97f7c300416720d390b108980257df1edd0451836f4188608270b4d8789a4bdf3d910bb54e7be2dba176b048c830f243df1e89042987ffc174a0d890bc4879a45d0932ef8f448214c2f4a17f89677c7a2411523cb09277c28b43d5938ef8b6e87a2c17e615fd048d85e4a5edf0ab304294ddbe7862085293b7c20042dba08530baa8cd9c605e0d17049b8237c3e020ddd1fd78db4413160d8b0bc5833cc2de60bf3060d82d2c3e361f930bc98dfdc1026095305b182a94135d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175f057c909241836161b0679827cc2ed61deb06d18330c18a61fff178f8f48410663ee105975892616c62d9ea124c7e4c2f26176324445b1263dba1fff0b66956248092163f0f66832fc3d6a33c505468ff74193a0caca024c7ffc1b9a209f065f5be2691124df0a7c4c5b6c2ef60b07052887ee43cf217d4adc4c5bcc19356b89841992e269a420852b9c4c210c659153898f12834948212368105d75762618a60bc70fd38a3843eb95589862985f6c107635c10b4d82e6c18e60ba7198e54626160e1f0705cd8316c10761fc7252053a262c520b291d6255a261b3a1f5cb344c7c8c14e54689a14482e6c10760a8904d4836a42faa28250fae50a26160e0bc70bea87ea43eb94c89841698422e913648905cd91902c9130c53058387e9c44a558898600821842be14889a60499422e1131fcd056e542262d120a89069887d042ce26f098f1885b229e130a890bed85a6c15f60bfb10445ec262d12630905445ac2615124cf106365cc2644ca16310b6458c2684123040a184c5c6419ca0d84ae84c29243fca3e80a684c7f4c174e169b18df594262dba08533904830f42ed60cf304f5913c41b456109a70485cfa8213617106775f82619ca171904c25b8262d321f40a704c5fd4c2e1760985cd8366c59c96609862982c1c178e1fa70bea8eb843eb972098afe85b72a41316893e0482a2284131e7133f85f02618020b713bf85b02618e6085ca604c5b742e3609f304758d2928813082d19205e02618020ba70fd38319c2d360b9b062d85f6c1b360d3b0b4482a24efe31f4104b899fc6146216c8a3f8c21c43fca23f8adf8c2a6c1b36169b05cd85f6c3c7643f18b4482a243c6209710b64537c6a9821792baf8c78941a4a1fd71b4082f5af3e378f10429567c618261fe33468527c62d360826b8f8c24743d6a0add04e38371c2d36099b0fc38291c5f6156f1863087d02cde316dd0511830f42ed608eb0679827cc13d6171b3e288368af9e31e232768573c6158a16950462533c63e8e74f18b4d85f6aa9e3162505a2593c671c21f5ca278c2acc536178f1b4688294c5e3d68f1afb88330c1b463bf10ef58338413e61e0aafb8c5cd4196e1fcd23c05ddc6b6e268d12a608bdbc2f257b71868e822cab6e316dd0429827745e3e59710561830cc3f260a1b0f0d85bcc2be61f2b0b5585ad43bfa0a0cacb8c5b741b461deb04f98586c516161718b6e8314cc36208650632829942c2e0d8f040f82a7c2d3e0b9f0fcf85f541ae60907058385a6c17360bfb0413821eca0e2447104ee96ec288e3085334688294c5e3e0cc32fb099a42a0e31edd0b92878941a4a45b104fb85dbc3d5e0dbd135485b641ae20dc4add8c7b743dfa0dbd22d894ec65e3e16c30b6e8368c3bd609f30b0d85e4c2ffa5f611be4516c62e4a1e250692827dc2ede1eaf12e489aa2c36308010f4485b74906209e10ef082f8410ae0c5704ab858041a02175706b99b4c413ba4f3106d1857ac3bd616f304f987b2c3e5609ab05558586c91620d950f5c522c62dba0853178f85e4c3f260a330bfe85e3467614f3184299ff44b6622f1f06199ecc6a9821f92ad98c36542e4a0b250692833842c1616f304a587b2cc2616d318b6e968c482620c3d0bb5833cc3c9616cb201883654164a0d253098c2c6419714131a7888efc451e217350b9283494152e1fcd067391e042fcd5a31b6188368c3bd609f30f058586cb062085312189a342d8630cc30b6e830f42ed60cf30505900c4b063172505928338290636351056f87f7c1ae65fd0a018cea4c5e3d7fd1bf2895542bfa354c1051185b749ea276d13ce88368c13d61deb0679827cc2ed60aab061e82834bec217350f12834942cbe08ef06d787f34677179d184298788cd1a21e250692823bc1b5e33b90fe68597ce1824ed185618254aeda31ff505ba825d410021e2306669234413020cc13468878941a4a08ef2030836bc67720da30fe6857ac2cbe16f304d582e32d1a3526127305234610a608f30f799a94419e609f333289bd462e360952a7a8c788cb6a216dd1be4824349e225060ada8c25d4cd2240613f28878949cc163518b6e8214c2c866c50aea8c33042d8216b8a6a8c32843d820980aaa8c5b7410a61dfd0afe8308c121a09530b55830cc2be61e1b0f495f9461a36171b0679827cc195608eb31605994610a60a531d498789480c16a51847987bcc19e609f304f58ec141b457c51842985b0c44296c518b6e91444de2266910be7877fc2ffe5b913fc8892e41b4637c904f5835d44f217f918b6e8346c2e360cf304f9832ac11d6090d3dc8c35d418795b9184009164449720d1b0b8d833cc13e60cab0f7983434121a1735045a97a44137d459184008368c6f923bf104f585cd4116a0cf304df823ccbd231fcd04c087c842eea3b71053f59a46100216dd06b98368c6f923bf104f5857ac3bd60cf30b79827cc11e6176b0f658586cb1220c3d3c48c22d476715891840085b743eea17fd04c085e4c1782082106ca826e2de237d113d8853c462dba1f430fde85ef4c7420d0cbd88c5b0c198616dd0429830f411d6631184f985c6c44297d118b6e8214c18461dfd0486832ac19e638c8a288c5b74c8c25f610be7877fc2ffe6411125c8346c2e360cf304f9832ac3d561ef304758cb441a1e15ed3a7087f34137e52119d0282004118617350506833342d420b8d066082602c82308533af0920441b462a1504f5520461446085320089d484137d40118b6e87f34123a0cc3061e887c415d60caf05f9946043be60add1968857b41a1d53e185a88336c15b6169b04cd87e1c148e3a24baf0c288c2d8608010b6e8214c1b4609eb0af5877ac19e616f304f9823cc2ed609ab0b7582aac65a20c3d0687857b4e9c21fcd04df85cd4141a16a104c0833042d821f8d0519859f2e9c32781113482e6c3c620d9b041d8d4ecd88148e18f4487f942fca0a490b9c9fd8612221eb8afb0c20042dba0d7322b0827745e3e1dfd0afe85e4c1436161b0f0d85bcc13e615f30f95877ac2d560da3050682b0c3d82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99b05cd82a6c14761f870f2382e9c14b6173b04438291c168e1ea70b6d8591c178e1fd306599c5e42fea0af9307c85b3416a160f9b7bc95de43ffe77790b8f5bde63ffe0cff3bbccc8b4f2f15779bdbc820b49d114779aa6090922f6f31fff0fbf82d3c2ebe0c6f0fff953042dfe0d2521249e5e4155a65790fb6555e62f9a0b50b2bcc59ac89821e6abcbcc58b42e5a1f2d05da8778ae2f34279191687ffc2d1a6e792f3cc348c165d6e799772830043dba08a306168294417221f41063a832b42e9a1721047e8778a84f31fff0b1699ee43efe0cff05a785c7c2ebe0bbf0637858fc15f250790b6690122a0f31fff3fdc825b42dfd7fb98fff85bfc2dba0d25346882774a76167b9bb2c93a228f731fb705bb87cdc17ae0d253bb85cee6b5d251d9235c986e43c620b1d0b448eb14eb7317db0fed85a6c13361e470b9d8221c168e1ea70b1697502c373082d3b5c506e62d9a51890bea95624e8821688bb5cd46242faa669910fa51ae618021e890f6e8314c3ffe1f7f067f85e5c176e0b4f0b8f85d7c2dfe0bbf04b6858fc3c6216890bed87f6c1076169b04cd82e6c15361e47041382e9c14b60b470f538599c160e162d0bea82f9493b20cbf0f66968e43e8208c10bda82be42e5a08ad069482a7412c617210fe982bf43e2a0b150ef182cbc3dde0c0515508a2243c4a16130524829648fe23d9104c9568e63e420af90f6e8214c18a61fff341c82c54122a1fd30597820cc153a7f1906de87bf4e18225a0b41cc7a2410a61fff0f77878942c2659d9065987c54165e2aa114448292418e21ec30f088368c13d615eb067985bcc1396082b068d87b2c198a1f4504a98bc042cb239ef05fc5676618a66b890fe9527663d6a0c9d0b965476618020aad32f49fe649ab20b71386c85f54e2320a310b4485f6c3fb6083b061d85a6c13360b9b0fcd85d6c134e173b0b6d831ecb8b20c530f8a87f4cf6b24859054e85ca2e1b30b07350c82e6c14627f59841d85a22beb316910b945bd663d12085306d287e9441fa161ea3acc2d8c12657b59adcc828c42d121fdb061d8266c3f36173b05a38599c18f66c58a6acc2a242fb61fdb041d830ec2d36099b05cd87e6c2eb6173b05a38599c2db60b07063d959642fa976598f1897502acb31edd0629878c4e4b21fb30fe982a74af31725986009b1643e2a7a1906c09716616225ee8b62cc30043dba0c530fe996e64153a17293f8c858847051485986008588448a20a3904e287c4aff330ba73c0485a6c16e277998bed82a22af337f1906de8300c16060d38adccc300418a66919054485f6c3fb60c3b0b4d8266c3f360a9b0b0387d1c158e0ba70b9d85aec110e0b470b33831ec170e1f410fe9820cc6e626a990fff833fc8d3166998416956228d331fff394c85c7cd5335589041695262e5331edd378c952643c620a9d3f8c836f413ea1f9d0b3655266113a78990f1885ca2f1330a2904489a266fe32634104f1832b411661e4d0b3a5fc666ca216e306565bc663ffe17f50b7a859b43c620a9d0fb685ca42cd60cf3068d8214c12a65519048a93464105a7240a68cc7ffc12460b2eaa8cc32543dba1f9d270c944641b796919860082dc4e2335bf10fa05446619b23140b08cc2bd41b7941198b6e8214c2f461fa304c9538663dba36510446825f43cfa319ebd0cc314c3f665218b50cc3004120e214105835486618020c5323f482a242fb6083b0b4d82e6c15361f470b6d82c1c2c8e0bc70fa085f5418e6166d0fd085bd49fd20b1d0fae53fa611460a5106a883244185947e9860082dc43e820a9b0f4d85a6c13360cdb0bed8241c3eb616890bea828a43e2a5ee8b2f4c209c144e16270b4d82e6c18b617db0f1d8216ca41141e9968285b72fdd31fe50fa257ba610a20a50b774c30042f360c7b0fa087b641a7146e9842998c443de55ae98400830042dba1edd062987ffc3c6216890bed87f6c10760c3b0b4d8266c17361f9b054d8209c174e173b0afd82d1c2cce16db0583831ec170e17d505f2922a410aa0d952034878941a4a50690fbf833fc2f2e0bb705a785c7c2ebe1eef063782454162a0b2f0fe99b1a47af27c69060c82a6419320dbd0fa087bf42db21f21061e834e451120cc30fc18368c2c7e15eb334885bcc19826ea0be34c28e42d8a0984b634c7b743ffe16cd202487b342c7e0cbf064e85ca4475232c917f7541a6ab1216cd3fd4501a6179e7cc8bfd4c5b7410a60b250f1283494163a17290508996a4db5217a30fd187a4c2c361fcd04f985afc3bd62018b6d4c5b74d15261a90bee9d722cb531e89042987e943f9a161f0f618368c51921eb8b0d4c20042dba66a9041a830d4146a6f492b54d832414bd66a98b949982410661fcd315493824105a4b89041f58aa610021edd0f0082c04cde20bd70feb82ef45fde0dbd0fc19a3c43e6d68a991868cb92915308010b6e87ffc8e5209e90af482fa42d1e0b4f0fa785b3c4b3a0bcea394c7ffcf99246290fbf833fc176e171f0baf82be4d8920c532ca4984a43fa60833178f8a3c4153a1fff0b9482844a5920c91065f584a63ffe0cb3058a87c54d1a21eef05978284c2cb23784a314d56242d9a0af9040085b7498520835061a828d417de08df0f6f96322985344292ec087b0c3f9a16bea214d37243d12085306d287e94113e7bc9330497f243f9a161eafe4cddfc3f26096339a485abc3f0a0c19107e5ef2618a6089d0f8e87f4c2c3e0b151bbf82dbc3f261793050992e029b9345c93ae4c7edc9c1244090f1f517262dba0c5320e4822743fa60cb328e4da34413ba6f88a0e4c5ca4cc120a1104198bc7c51e252c9356483134116609633d985ab26196e4e092204820faa5931fff0461888a41b457cc98fff82ddc2f3e0bff0b7f85f7cab1216cd057c93222b1936f49052f82c742e520a113064c7b0c81930da305c68cfc42bd56f4985e687c7410be1729330482834189a083318cf8258cc74173498b6e87b7412c61763045985d0c195a0da31b28827ac1b7a0cf30f7e8fe42b2931fff0fbf833fc2e3e) (ReplayFast.packedGroup 6 0x99b05cd8336c2fb617bb048382f6c1b361689054485f541a6230410fa09622417420a5130ca99212d86b464105cd82d6c2db60cbb0f3d833ec140e0b0705e382a9c2faa5f85356a93d042f221f5d0434829441a3a1e712dea82ee479795bd5860087b743e7264850f48877941af217790b44858841a0617db0fed85a6c13360afb0413857ec100a0dbd0af185e12c3ab24650b64828ec2c760d3b0b4d8266c18b609c70b638319c990a6ad58691832ba95ab0d7337aa973542d1e0c1f2faa8247ab9ab08010b6e9c35413d215e905f487d3c2d9e1f8f0b27825b4433970d5a7529035415f26954a06ac217c12da1e5eafaac25b49d496f5586008314ccbd27f992df89ba942fb6083b0b4d82e6c147608bb0fa38259c178e3c110b64825c4173a25a50fae821a41a3a48950fe95a55618025ce520ca85b241476163b0f1d834ec2d36099b05cd8316c19b617db0bdd8241c138e0bdb0f0385b1c1b360c670b4482a24dd4a0b310698955949aca30410fa09622417425f8529ca820fc187e0baf06778584cab2a17d504298314cc10a54c104f28264c3fa60b6306599a412a72b096d0fd787cfcab2a4d95324285f529b2b559528ca82942ab2b4c85064a94c1419661f5d2c828307416ca6514a8cac5f54c32b17b9051c5065618020c530f949190417360cbb050382f1c3f4e0b671e089d794fa0a1e6505aa91c54cbd25bf104b882e74dd4a08690fae85f6c1a3a169b0fe987d1c912b7f1506c8831443e820d313b8a5fc563dba091305398240c2cd977158f6e836f414ea7bc0a38ad55949aca5e1514998339413ca0cb32ec4830749a2a083f328a82eba9a2b096d0f9f87ebcca2b7915228ad74841b4579158429827ac2bd60cf30b798346c19360953056191d62bc2b1e893a0a825b43d2e16b70f9f87b0c1b4609eb0af5833cc2de6098b066587b2c149209110f5c8348c2e717415840087a242dba1f37044b820fc3d860da304f5857ac19e616f304c58332c3d961f2b04d58292412221eb904dc85ce4fbca5825060e87e3410420a7d055a5f7963bca0baf04198246443e175e5860087b7418a6091d2c1299c148d125d890fae82a2413ca173305ce85f6c3fb60c3b0b4d8266c3f361e47041385aec168e0c7b0b1682cb4e20a0d21043a90d02b9cb0d950692878942d2645650b649190417360cbb050382f1c3f4e0b671e0899d94123a58250fae82ebc173a096d0fd759d96fa0a0b553eb28a4cc19ca0baf0557825b43ce263050fd75f596c0ca55653f32935961a7e096d043f555963c7e096d0bdf5159614761e3b0b4d82e6c2fb616890598834c460820aaebf32c214c18a646413e8282e6c16aa0cbb050382f1c3f4e0b671e0898194b8ca096d05d795194107d5c6584298314c3f5e1f3f2a32d60942dca1ec3060e87f4c1b460cb304f5889242bd56065862996fc412e20b9d375287d7410d217db0fed834742d36099b0fe98779415f60bfb064387d1c14b615fb0598830043dba0d91062887d04c34a0d130412859b414e60d030efa58696100a2771064c824b42f096ea59160830029d4b4a4523e297292ad4b08010b6e8214c106a0c3505f78237c10be0a0d065582aac743a16aaae52c20042dba085325129ec94106a0c3505f78237c141a0cab055585aac19e609f30af98346c3bd61e1b0fc985e4c15f2281d06d15ec96da4a0af92fc28587c3d860da305f5857ccfa4b164b0595887bada4b0c53331282cc42d1217db041d85a6c17360a3b05d385b24b04a0d1d0fe9832ccec4a1fb7057c986c2ec4b0af928e485b72cc4b0af90400938243c0247b8b512c2ee42fa94a25860f878fc10be5c2505d782be48ef15c25859885a242fb6169b051d82e9c2d920af9241256096bb1216e52344520962dba0c532fc29f414107e16e51bbf87f4c2f260cb3244482774d1a147c58629821541a4a0b250f1293d14dd8a085f0f9b94e24175e0cef05cd878ec19760b070fd385b243ce20d150bea85b943fa6179d04348c6a4bd8b0d230b175bb16100216dd04299c314106a0c35046f826bc3ede0a0d16408da0419560aab05cd833cc13e608230f1d8346c3bd616c906d183454ab0a228906175c31610024e090fdb87804160247b9347899bc29e8b0c010f6e8314c2d5e0b6f05988b2046d02168905cd85f6c3fb61e3b065d82c1c3f4e3c110b4d8266c2d920a9b04138296c3ce20d150bea85b943fa65d890bce8247410d26f5906288364418321f41059c891445b922770a522c5b7410a617a30fd187a4c2c3609f30ef597e142d7e0af9100c591162d420ac104c05e11610a61f930bc98b9fc16c61fe31b7858116141a40458b9a8e812ff0b59f126f857e163f9a3c112430889a463227608b3c2c2b0c5e3d478584348b28486095b85841691024970b2269243082e6c1b36083b16729e10419b62a2511085d616b3e21792aac2c7d6414723c4105cd879ec19f60b0705bc889442fa9618584168f04417360d9b041d8361c2d120a890600834c48c821f410b648318414761f0d0b4d834b47b3d7c8584a98204c13256c858561824ca990b0c530f8a94c1455496485862982cc4c10a4641338282e6c3e660a070ef2582162d920a3b0b1d85a6c1336080704e385b1cf609670586d4993c48c817b05862982cc43bca0d53068e881e2a60b6c09062958c161a264f08a182c34543e257d05ba44834748d116d058f6e87bf418260dbd04c982ed412c608acac82c214cd20b095305119c302e20b0c530b9987ccc3e594105b774836f2fc0b08530b2487b2493f21e7304b9835cc3caa45f932fc82ddc2f3e0bff0aff82f3c2eae17df04a98346c19e6166b300285cfc43ea083b05cd82c1c105a4e892ac485f52c00b17f5362895fe49d1251890bea9562443e957f98fff92fe4155a08ecbdfcc7b743cfa08fd059c52fe63c620b1d3adc85a22c7f316890fed820ec13360b9b0b9d82f1cabf3322d0b94597e63ffe16fea2fcc7ffc2d9a16ff2744906e293f30c5339dc858a416520ae50af2824a42d1217db0fed820ec2d36))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b066d85f6c118e0da73106834ec15121f5904b887c4c2d921fad04488597416a142ed8f8c85c4414f15ced860082d441aa20d9105d085b2414520888bc76c3004d21a1edcb476c300c178948ed8f6e8228c2e3208790be1975b42efa1fbb105090c22eedb32d1057c904b2cedb08c333c251db6172208d905b8835e4151274f10fbd54db610020ce1160282602fadb08d90fa0575b611467bf90be1535b611460d790bbc833642e45456d857c949b2f2db169b05cd82a6ca2d9496d8af6977d2e2db24c9066d545b610766ea4b0b6c314c10ca0c650bea579b61612566d0b84539b6a1120c00bb36c7d64b3e9566d840087a242fa21fd11658569b62e2a4f40b536c20043d1217b11d98549b6100216dd2096981b449720d1b0b8d833cc13e60cab047583434121a17350f9a830f43eea0980b036c20042dba662d0686824342e6a1f3504c087dd4187a176b0679827ac40314bad8486835d49ea153ad867695bd2c75b15ed2b7a50eb6915a16dcbed6df2b47f0a552cb6d6c7a242dba085321569e4b419e60c8b0f1585cac13d60da305118788c187a08eb0575827cc17e60b8b0b8d877cc6da20953196885c2416121e3316778e744149142adb6569f2b68dd21f4335285b2b665a2552ca656c5b74de5a792d06798322c195660ad1968922b63be60bf305758e812c15b08010b84834343f823770b796c5b7410a609dd2196833cc19560c1b0fc98358c10fa0d0d0f118b8dc65a1432d84798cb44aa5a16ab0af98786ccde9552d840083434f122090cbc96d64842db9592d840085b741a1a090d0b9a87cd4d859412db52882b0c10a61ef320f4827cc18466f50b316c5b7410a60cab05559a8b619e609f30bb58346c3bd60da3046182b0cb9816c2d85ba835d47e81742daec485b22a85b08010f4487ffc11020c81054087b8413c21de105f0831243ece1ee70b0b82c5c1b2e1797062b8255c2c020af925e65af36fc0a4ad4a5e6c5ba49b9a1f95125c8346c19e616cb055187ae29b9b5ccd3d66879b4c39a089705f685bb42eae0ce70f4b85c94ff0961cdab669382458020d5d160a8f4929d9b09f304758e812ad9b0c251cd3941342ead7acdb8a685fd4859a1ea5067385d5c2eda484ca166db534819a0ce6ae66c7be43bce618d1e44833cc43e209eb19605e33610560c2b067985bcc13d61f6b058d94502819b1df90bab9dd3458027e05329a5dd36174e1fa706339fe642d360b9b062d87a5c2fb60d3b04b695304f6122125040b5b5363bf2794d06918779cd29a7c00a2a6d2ed48719794d8bab85db4c361694dae468330cf519714db0a68225aa29b4a4d0f6e585363dba1757312687b541baa2c0105d387e9c2d360b9b0f438d1745fe24a4db43a8210c2dfa0a8cb126c77e45fe2440905cd8361c144e604d24269463468ba68750b9282a64eb19484d86128e69ca09b62493d98581363dba738d0f528339c16da558d0f4b82ef41986698d06de82a5c678a0b3520645ce36a31a687505de95632871b79f1260485b74aaa21dfd1be45d636437e17e6aac6c2db43d2e698d054b8288cbd19698d9db887ad42dea3c98a8c6d1a3419cd618d8fb29dcd42d863a2caf46c5b74187a176b067985cacba42648ca346df814c3097a8d8fe68bfc4152e23a10b9a87aac81920cf3068d892e2b91b16dd0fe682a5c97120ac3329059236156a40c8a246c2b74f11b69b5066e562362dba09eb13c88200413d61deb0679827cc11e61f4b041c830e418b22e78b386c330c2c322610bd86c368c19863d20b586c332c2ed617392986dbbd47409630d8bd0834e2861b082d062f5f4363d12098b042582924136216a8aa86c7a549711650db59a834e28a1b0bf33c86c77cc65a1590d8fe882602d21b08d9066c98cd2e21b2b1d062954436140a0bf8b086c2734109e16cd0f668293c3e3a0c9116b2955e2cc1b744111345183611461e3b067d82a9c2d9217230b8a82de2c41b08a3043d8249c47315c0d8f1d833ec2d9217152a06c5e442ef1640d842d8d1a41b79780d8f6e821ec144e321f051c5c036fc0a67f4a806c2ec41ab1600d8b7d877ec100a0d84affac26441ab16ff584c5957d419e608c3138e59fd63bf26d35160082e9c3f4e0c670b4d82e6c18b617db069d977d69bea1688b6fadcc242d114df5a3209bc22ebeb41b50544557d62dba0b8b04f9823ac528d59f5848a83712d3eb09eb0ef5833cc13e636370b0d8264afdeb15eb2dc4824caddeb0cc3048c825946c9156f5857c9abd2cdeb08530bc987e4c15663636b57ac5b743dba7575046b9eed49aea1f5506ea8b004cde20b7705d385e9c3f4e086704ee82ef42e4a5261273085a6c13360b9b0fcd85eec11f60a2704bd836f43dba2451060c8e19c17ae1719219a87ce41006160305bc8248c1bad4d75bf3a99bc2eaeb51750b398b00416ee1fa73fcc82e6c2d6e75f13fc2545d6fcea0b7706b999bc2fceb0bbd0bec9ced4c4ea4c75293a951d416ee172506928235c17ae1df93478549d6105a1f36b13ad9ad4173668750f9b9d1d498eb0d7305bb5d1d6c8ea5475bbb882ddac8eb5875223ac235c2e4a0b76ac3add7c416ed6875860087b741b36087b06c38289c1b7a33c50fc1832343dea17030fa082c8412717bb5852a9b2d2b76b1e09062a83422976b17253b5a5ced62d9a09cd0f9b830043dba59b505cd8366c1b0e0a2706de87e0cbd6a33c4acdac77e4881169b5af9a8314a936b1df93f0297e12a36b16c90b3887d02836b0b9b0f3889a42bd6b17b5064693ad63dea1f40bb5aca3c49e223bf0b35ac314c3c760bc70fd38c38419ba0d1d058e93cd2c56b0af50b7a836f43f6a1f40b65ac255449720d1b16388befac96b0dbd225ac314c104e0a270b4d82e6c138e1e3b0fd38c38419ba5f358f8e85c749e6b28e10b645dcd62d861eb8ab9ac20043cc20b6104c05ecd68dd20ac335285acd618021edd0b6c82b64c66b6e0906de50cd63dba0c99054c90412da6b6185329a85b34970a3c10b29ad2b54deaa0c0130ea9b0d42d920a3b0b1d878ec2d36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f8905cd821ec144e6cdca0a1c5e449db97e4384e6825d4a542090ca721c348c2e5d7643b53682c22ac871fe335c05990eb486179304e691532b48709cd2a605a90e139a542ca521c214c808668bd0fc98eb6c16c60953110f85c6c3e360cf304f982fcc19161ef30bc5979b2908709cd2b5294132a08762490fc95810e3bf24782a021c306c1236395d067982fcc14d208f30f458917a8f071fff25c185ba4b3056b838f9c835e297071fff1d449160c3e2e1737040f82d7c3ebe16df05ef8997c1b9a165ea2c1c7ffcc10659838f66832fad307085318a38de1c3d120853060d8286c2c36091b067985bcc13e60bf304c58272c10560c9b069587a2c6da2788304a98205410260d5506b28292413620909288687d12f1071e8905b182d9415860933050e97422c1077f030f6682afafe0765030ef89140c8e064103298155c0e2f0e0c5b053d51c0e18a617ed0ff6836dc1a9e1ea5308e54c0e139a15ed0f6682adc149e1ebf3cfe820faea070c0135fe87b72ca0779032281c7b342d2d7903b48187b34156d6903b8819240e3d9a0a96b881d040cfc061ecd045f5040e3d9a1e1ebf01db80c3d9a1ebeb701c86fc3daa4a032d018273417ee420313b75680e196e0dcd0f9b5280e2fea5bfd13b78863c8407219f040082d8c3f260c1b0f0d8246c19e615f305f9823cc1316090b0f458db4448be16c1057083284154209090be8878147a661ecd045282bbab7fb1ecd0bfb5aff63fd22928a5fed4ff4d7b973fd8efc9e7f2a7fb1ed51600889a41512544105d35b7f618a61e3b05e38f7042fda1fed05ae5e7f63d4a417cacfec5b7410a60c1b35168586aa3fb5cfd1fcf8cc0ce2fa7040af7ec30043dba0a8d315a83232adfb0c530bf68207415ba1eb504e38371c2d36099b04138291c5f8a339eae7eccc0c6d5e744118c85d3f613f27e80aa7ec24545a4964fd860085f6c1076169b05cd828ec2db60b5106a8903f619221f111d0057df63e1a0c0117129ddf61aa2577d8fd087d02cefb0c532ebe85fb43fda637d25de85d743daa7e7cb1bec2f542daa7e7d05ae575f6eafa16d53bde8f702eafb1edd33de9d1f43daa1f830421992d2d2fb0ae90f5282a22e2fb1f1d056e545f619ba0da91ae2505f6b67a468cbf3ed8774178d5e7d86c390af2dcfb1fa727de539f618021edd0f4382e1c2f0e169b0fcd8316c15360827061d829ec3e820a8904309ce241a714c7db20687d02e8fb553d289e8b004174e1fa70b4d82e6c3d0e0a273e1e541f63e1a1e8706c385a6c17360ba727decb004c07977bd851d94cf43c7567bda89e926f28f7b0c5306c78353c1b9e4d08a5dec314c2fda1fed06a7825fc16fe08bf0fae82f34138e0bc70b4d82e6c1536082720de5a6f617ea1f0ca4ded6cf4c07a44b505cd906f61b0e623cbf5ec2e2c5ca2327eb75eddaf41b454ebd861d948f2ed7b62bd042955af615f616fb0f7d85a6c17361f9b0bed878ec2f366df4b15ed12f4536142bd8513988f2f97b1f7b047d85a6c133609c70b1d85e9c891944bd8b6e8368c18462b78b45ec5dac11d60aeb0679827cc17e60c8b05c5877ccbcd94f3d8fff8c9fc64f216ff068782fb42e7d5b3d86ea8b004174e1fa7299ec5a6c17361e873f6e5f4f6123a1eb5056e82a3469320bc6aa9ec2f34896a603d289e82e6c1b0e7c3ca49ec24743d6a0b2ca89ec366c7e120b9b0f1d87e9cd36a30e0a71ec214c13d61deb0679827cc1a36161b3e425a8f63d6a2fc538f85c8f6194a7b08a91ec5a94dbe9623d8f6e9ce24f87b0c010f6e82a34191a09b506da990f69d6a0dbca21ec2a34191a0bb5308c5a0f61316305306798ea4aa07b1e3b3a16580f63c760bc70fd39e23461c16fdd8efc94f742bee15ed33eedaf7410be17df06c19cf72d7bb082d330696e12e7bb468d35e654f76b3ba085f2eee835cc2fbd5dddaaee85f7c9bbb172506c195a92abbb176d0bef5977618a60bc70fd38aa92b3bb17f504168f9fcc3ba66b4a8eecc904c3bb0b9b20eec361cfdbb514d1a2e57b76f9e20da2b76ec287412654edd8f7285b22edbb710d1e0855b76138e0bc70b4d82e6c1476083b24b652b76100216dd04f488eac179d42dd842982b0c14660d8cb66ec7b742e322451059c828e41b7a1f5904be98032d1bb60dd0b9287ddcd152219cb06ec967447561f76bfaec30043dba42ed350e87d02eebb17db069d925b2cebb16dd06ba9f6048a295b5d8bec92e74134a1e17061b858dc131e17ef058f8327c133e16e90efc82be4acba179f06b997972d2bb16dd065585aac19e615f30bb58786c4a3d5e5d8b6e964b419562b7f0555559762f3e16dd06b99517465a217250479877cc19e60bf304f58306c15d60da30bc98230c6949545d8f7b87a94ff3a0d250f1285abc16de15ed282edaf346d02405d9bdc8b002ff3b7b9d0679823cc2ed67d250af985aac1756431cbdcec292c3c5621eeb5cec7ffc3c394b9d840087a24a93a17510fa88334411ce16d7051b834dc136e08770f3b8780416026c9d0ef89eed42dd20af90b6e99bc413ba08c306d1827ac3bd60cf304f985dac2c360b770b9285e4cd1a259f1143f85adc50ce53acb64ec235c15d21ea531d655276de3a456cb24ec2834199a409cbc4ec20041b2a609d050685a84b0c2536cb04ec5cd44de1409d840082834a63a40c8b78ed68743caa24b920968346c2e360cf304f9832ac3d5608eb218e54c76198216a129b650c76a42216dcbe8ec2c746a755d1d866d85b6c2d360b9b051d820ecbbe9451d86a382d1c2d36099b054d828ec3fb64e6cb08ec57b42eba7e1d84e382f1c2f8e4e1d8b4d82e6c3f360a9b041d87b6c45c95a1dbbb69a072d43b08d905c89e0341a7208030fbc508763dba0d25266082bdc15b20af1051c8209415320b1306de560761a460cf6b40ec2be4100216dd0429998b48a2a09eb0af5833cc2de6176b0f65826ac1ad616eb32f687fd42d420d7529b6830f4198216c1046187e342cfa0a333f30826e2cbdb60450b6e517b616e62c0105d385e9c3f4e0c670b4d8266c1736) (ReplayFast.packedGroup 6 0x7873a03982e5c16be6073040785c942efd60738efc91c0a80e70c0134d9877c4876617e10ff0877e412a21f570b6d8349417361fe7041d857b4c7670b310b4450ecef3660d250f12916cccb6616d704c7986cacb6715ed24da516cecd660daebcd9c5e7c3bf27412b4d9dfacc11ae1ef70573986ce139a1df924185face2e4a1df90fab827342f3e0b7730b859ace677208eea359c300417420d50ad59da90c18026733359985d4415a217490fa4858dc14ee0d773c59859cc2eee0af92c995e2ce2eee0d733799902cc19ae5f332c99582ce10ea0dbca059c7a94123a3ac4af99c595496656f33bb9982be4fca57733857c9d84aae671ea5044459cce11ce1e17057c9e4cc3ead6b33857c9d4ca966709cd26565ccce11e61df3067982fcc18360aeb0fc98a1fc7f617533b499826dc163e177f3c99c35ccb2675fe33b095a4ce3d1208532919826941b4a17a5061b8263c2fde0c9f04cf8594cb4660dd53d19dc0cc58015a33a4f187bdce7c61ea524da548ce99a616730f6a8375416e6177333e9990ccbfc61f9eb219d5f4cd0667033069b95b4ad0674fd32ff1877fae0670ba706338a7242d360c5b066d834ecba854fd3960097f8c2ffd57d3856791ef2cfa70c533f6985b5c146e0d37043b879dc16ee1fd305d38319c2d360c5b066d85f6c1a7629c92e769990c11ad59d38f88834c416a232910b445474e11460d4d3da182532fda776d33b0987e7adda70a9912ae82ce2eda746d32b69c7f7c139a5fd0a369dab4cec261dfead69c218417b16ad384e694a84b486090d06ba8348c9ea20caf0bff9f00299a75e533f2997d4c146e0d8f040f877e43f3e0d7337f18cb4413ee1ea53d495fd4eeea616dcafa9d4d4c1a6e09cd33a95dd4e7f0a7dad245659d4e3bf24b531968877dc3d4a4830a5a9d1ba42d866a50a9a9c7b74faa60abd32c95f54e18021edd32c985fa43fd20dcf049e87cf4dcfa0b9b043d8249c11461df90621878e282a7091d2da15f94ea7c65412af29d4e4c16ee48530fcf9a14c3fbe5a5305679184ab4a77e430691877e43bfe24ff13c09664c17360cdd056e8366c2e3a17ff0629947f43fa60d9d04975a14e3dda60a2a429c5b74d72624b9068d85c6c19e609f3065587bcc11d609cd0486954b4f7217b9385a88d724b6856b9384e694a84db5a0d0ea9c9c35cc8326619326c99d64ccc861df6a6c9d4f8c94257593b2c99990c11ed65938efc9664c123a0adcacc9c271c2f8e169b0fcd87b6ced456193b321827da832772930af68247415ba1fc7062d87c1c3bf21ea530b65ea4ec2da09070583938742e0d72938f6e8314cb6260cbd055e8790c1a8615ed3a49c247415ba09c706e382f1c2f8e169b04cd82e6c3f360a3b0523820ec3db6094d05a6925b418ea0c91056a9ea8c1aa15b138af68247415ba09c706e382f1c2d36099b05cd828ec148e0b470b93820ec8a276913230987a9492d96913860087b742c6a0935069a878f4129a0d4d059682a447321761384e69690cd5c64f50a309c373cea057a1395f782ce2b427542d06e682a5a942715ed06738235c139a5a432950824341aea4f5106875d04e16ee6412aa09dcf8c8825641384e6985c2882758130af68235ab02748130af68335a90275fe30bbf8343c3bf21ea53ff1c27349c115fe384e697d82dfc708f30ef9833cc17e60c1b057585e4c3f262b87119852f8ece4617f6b9f1c57b43ded53e38f448214c3be26f6306d285e94142e0c370b4782fbc113e1e9f0b298307c93c7179f06b985b74139a58e33171833cc11e6176b3571830f4aa5a28f10b559aa8c77e16ae38b6e827741aea695d048658b8e100217cb065585fac18360d0d32a187e4c51e2247121d682602b1c716dd1968823cc19e609eb060d8368c3f2617bd21d65bd8e100216dd2eb1827a43dae1e8f04a78233c2d9e1ecf31b15cd8e179e0d73256e58d8e179e0d730efc88eaabac7373132b18795ca85a09cd044b5958e2dba4a63041e859dc1a7e0bff38b1c35cc82323eb1060d8246c65e20cf305f9823cc13161e8b1b6882c24d4da0ced043f5298ee546085f0f9b8287c147e093f059f8213c116e0c5f0b9f835cc3bf27063041f833b484460c3eb831c33b4123a0c3f28d197b1418025181160a8a27c11ba0b9b0b4e8366c144e1f41198182e4419b6169b0fbd9a68c19de1fb110928584c18360cf30fd5831ac145a16acb4d1c245413b248c336915468e3e220c75154c82d4419b6169b0fc385a32ed470d5105a899a8e3e220c913d51d7e0418015aa385de830f2d54715f30bde8b712e54748a304b085d8499467f23040091c8c13014ca3840085a0416ee7bb52c51833b42d6d58a384e69690ceb0948a3bf919028c19da60a3bf21829fa81470d7333215fc8e2fbe0d7304e6937729e4709551b688c1e4c445672386e696d728e4708f30f79877cc19e609f305f9827ac2e360aeb23a15f48e3eb25d23848a82f12da47167b0fbd9ae0aea470dd516009c5b412a14523853083232f2470801042987b34a9824515341e99db43f2615eb0ef58db442de609f304d5835ac1516170905e8827043f821f8d05199ae72c4471ecd228a5088e3d9a7f84be11d460417220add3e8e83542e84762c319cf5508e123a6423856e8271c178e169b05cd8209c1b0e6a3ca811daf0c15360d9b042d85a6c17360c5b0f438311c108e162717e285a34673d6bc386008228c3e82330305c88336c2db6169b05cd87dec114e0d870bbc8cf142e4579c38f6e8314c157a1e4306a1829dc127e339f04f687ad4123a0c47052385a6c13360a9b056d8261cbef96ac3860082b4413a20d773e6158b0e148e42c3985082b72f987091d04f687ad42e5a327118705530e2ed608eb0679827cc19160b8b1c785230e3dba0c53054894f841b860bc306de87f4c18e60b230fbc55d0e513e0b9b310651d0e139a5140bda1c2a443f855b43856e8cdc4138e17c70b4d87e6c14761edb2ea1c354416a20d9116e85d50e3e823981066d5950e139a0b7504865e50e10021eb906e082ae29287))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad522cd820b4b8b57e5b86008314ca3027c23056e833743e820d1d0bda8cf243fa633c506ce82fd2a4b708a50b7b5896e18027b932c0d96d0ab8b70c010f6e9102417360d9b043d8361c144e4d9b342dc2a34191a405b059085bf4c879405b86009ce6c3c720a610fa053e6ec4461ecd1bbf827acb6821f930679978aad73708010b608c812e7371edd26cd82a34191a1e390fda9b66e2e060dbca6cddce243db9759b856e83374cb370d1d160c5166e183e1e3f24cd835cc2e7d499b8f5282294154a173f05fb833bc175e0d23264d82be4d305569b8f0282422cd37176b0fb5833cc2de63ebb0615953c2e537601b057c9dc6ac53737dd067285c6411224942b64dd006c183d4c9b8b17820fc13f24daab24dd006c3c7d449badf89ba942fb6169b051d822ec2d9217150bc882e74b0955f1bb38696232de371ec30bb29fd82ee37401b060f878fc2e7e0d730bec877e4a6367e812f6254c6e2d9a1fcd341e820fcceda59fd228a87e4c13d615eb0ef59892419e616f304f98332c3e161ecb05459b06c17ee36d1069185ce43d125a1b3c919f06c2e115a1b84009754410021e8919028328412127c1b86188372467f16c1b8ef89f8149449741b86cd82e6cedba3c110f8a8a472b0371f1d0b2687c446322777d0f865806effd6401b841690faaffd7173f0b92877e4e01a0bf6bbf5c377c1a7e082d21f58309415aa0af92ebe85afc3d9a1ec32ec050fae3bf251dcbef5c5b7410a61fff0bfa906ac174617a30fd18218c3ca61e5706ab859dc12ee09cf06cf8377c1afe09ff067f85ba43bf246eab375c7f34dcf946ebb07583094e5d662eb0af68783ae5d742eb2dd598bae2e4a0bfea175cb004174e1fa7063382ffc2d360b9b062d85c941a4a17db06cd834ec3c1e523d0f37583ae1002666b0b3987b5458020ba70fd38319c17fe169b05cd8316c3f2617db06cd834ec18361e1b0679857cc11e60c6b0b55979ac82d6496b0f078cbc4139a51aaa4b5d4ff4ff3216cd17c8821fa82d7716324b68783abcd73eb10f079beac10fe1eed3fcc599ae17fe0d730fc98306c3c360cf30af9823cc18d616ab383591eace8d63eb124355d1ae100209cd32a18343413021fc11978921ae3d4a1e0eb835dc58c3c1e1eed043f9beac139a2f90b7d5c2004139a09750506935443d5947abb5d58fac4b757700d0f075aeae100209cd06919950c1a1a1f2f04c087cd42d7e4dab8fe6944f4a3f955ab8b6d878ec160e5c0d0b6485e442e2a6a250528546ae1a1a654312e8506ae6e626eaabf55c2ae4f2860b18b755c7ffcc09608ff057f85e5c3f2e0bb70bdb85d3c2e3e1f1f0faf859fc15f21df90fff85bfc1ae6744b2255833a4fa9544ab8fff944ac3cca0b553ea587ffc3be25f2b06378349490855f2b8fff83014ce561eef0f12964cace575c4b040087ffc139a52a12c999fd4ca7960cbf0f619888c13d615eb067985bcc1996094b0f6587cacf13a649d0b9c87b04f841512baea587d5486961df12715578ae142608131b1b538ae2fb25a2b2e25558ae18021edd054c8326498f95a2b840087ffc139a52a12c99836543c4a0d250f77831bca7960cbf3111827ac2bd60cf30b798332c12961ecb0f9599f2c165e609d050685a84ceba536d046196182cf9708010b3c85ce441fa1ec30b609f084c93953cb8f6e87ffc1a460b2f0fac95b2c1a720a3905be85c6457de0c0304019072c4d520b9b0f3d833ec6f2141cb86b882e44104a1f790ffd82e6c19f556cb860085eec3f760c7b0b4d8266c3f360a9b0b2d828ec3ef60bfb06438296c1876523d35a59832c3e820d7105c895d2c104a166106d6857d2c19708c10f88824c4a6da172105ba82cd41419574b8f6e835c4172208250f0187de2d6970c01064c85c643e820b91369150d2e3ffe7d4bb6a58303aba974d4b36a5c5c94b2654d4b8fff8303c3ffe59330f12834943dde0c6f3e2587b74114617d5048382c1c2e0e169b05cd87e6c15360bfb04138249c4e0226a9219a82a64d66a0d7112c88310af89709152f3c5712e139a52a12d2192eb2e8970c252c995512e1736644b86cd9112e10f60a2738255612e12e20868b425c7da41ad216c8b825c34e4f1da0b38b025c5ba4f51616cd0fe6950b4b6ba4a0b0b2f87afc196e0a4f0f0f82afc117e161f0b4b9ba2c2ce62c0106ae826fc174e1fa7063385a6c17360c5b0bed834ec15f2518ab8c5d75b4feb9518bac9985c943c4a17f7391e82bbadd1709bf06b982be4b2660c250efc98d42f517520b25059684cce46165f0f5f832dc149e1e1f055f822fc2c3e1697278583094137e0d732c99859543d4a0aa5045292f8c2f5e0aef2b058c51ccc154f0b8bec877e4ce15570b848a89ce2ce1709bf06b99782c15de7d0b060283494f4162c01057c9182afa1717af057c9ff8c58020ba70fd38319cf416169b05cd8316c2e4a0cdb0bed834ec2fee5ced13545782e3c4a7a0b160082be4ffc5560b99689290acc17733304295182ec0864e08bd05cb0543c5e0cf92c995282e3ece6723055b5482e18021edd0f4696acc184a085535219d7cc16821741056885b443da20a7706bb877e42eee172506928789419ae17d7041b95ccc2fb61fdb061d85a6c13361f9b05fd8209c2bf60c7b2ef9895141b795df38f6e82a6476520b38baf9c314ccee60865063282994122e0d8f040f85a7c173e0b493f79507ce1a46082ebf79c7e7c2e4a0d250f12827dc3d5e176f0efc993cc2bda0c011b4082e6c11b616db19818354410a217a12359837146252697cb279c7b7415361e9b042d85a6c13360c5b0bdd827ec2ff616272bb9836f42db268ed069c55dcedda61edcb3b9c7b7418a66d7306e98595c147a0d3d0eff8789413de1df920b99390adae71edd06299f9cc3da60b570b1e82cf42ffe1e250af7877e482e661738691822ba82e71f592ba15f9cef0e60dd505b985dccd4e61f1705af87f7c1a4a1e2522d95a9ce18020c533a3987f4c98e617e10ff09d48ab8e708f70b9285f3a98e757d338195d1ce172e177f0b9291c0c101d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac338b38358c16c67eaab8b3c264c14461e12b0b3cfe14b10d41678fff97c9cccce167f051f9b71c105a7e1cb333c7ffc838e163f05979899c84460bbf32f49129ac4cf0801042987ffcc94e0aad38138cbbc3dde09150f118254c10660ac334d3835c43ce257a73c8a82d8c7eca0a1d044285f04106157a78fff9159418de16c91b4082cc415ca0b9b0b4487cec2fb61fdb0b4d8266c3c8e0827123482d1c2c5a1729368295c1ad34f0c53054485f6c3fb6083b0b4d8266c1736167b05fd8791c104e0ba705a3858b43fa662a705d9826ccfc0a6686b153c5b743dba4f09041282cc41bb26d052d51836f2c94f1fff0fb65129e3ffe4d9b3e9387bbc3eb21771069c82a2418f61f9b061d57c9e3ffe0c0f067b8203c17ee082d3e009d3f2f64f1e6d2111964cca64e73278af68e5faa64f1fff0b1f82bb4177d7d278fff93e6c3cda7ec720139189c2cfe4927051f9b71c105a7e7ca493c5fd4e24f16dd05118788c97120c3d1b1b82b0c177a17350b3e83064c18d4627b41385fd412da722720639cf72e44f1fff045182efc165e5d1d2df89ba942fb6083b0b4d82e6c1476164706168bb92d04f1fff0fb69c09e2c261e2305119a7d2804f1fff0bdd821ec18f6169b05cd87e6c15360a3b05e3830ec151216892ce39b71ca47a480706379f9ec175d6dc7862987ffc2fda1fed0b3f828fc105a175cace3c25b4e38e6ea506df5c71e3ffe7c0905df9071ec7f673dcbf63c5b743ffe0c0f040799c1c17ee40c72bc08288c3c464b89061e8d8dc10660ac305de85cd42cfa5dbb060c83074c18e17bb043d85a6c17360ba705e399824645a503cb063c9144f42540c7860087d5419aa1ed506ea8b00416e6177331fd93a1c174e17a70fd38219c18ce169b04cd82e6c3f360c5b0bed82cec2f760d7b0593823ec194e0d9b0513825ec1a76758704ae9711c3f9a5d6d0691833dce0967f5d36c387ce42ef20c510bc882e442d921f410f9885ca2f88f0a231b1b5711e2eda7c8705ff857fc3f9a5d6d04df93c8c8e0e622304f5857ac17d60cf30b79857cc19960d1b0f6582cacf30e0a9539c3877bcfc0e6d873ec39ab52e70f0853040a8254c158648e0bec3dfd743eb23790b6c3c7b7411467fbabac3df0048b0e0d233d435161e2eda6ad4bcc3d2aec1aa959878b669861c1baa2c0104e6923eac30f09cd0efc87b3482a6083eb743cfd9412a54e87b1fd82ddc2eda08d6b343d56ac3e725c0cbd43cb054a7fa0cf6b543c314c49fe59932da198a1e19ba171d160c5f21e2f3e176d060f5b21ea90e176d06b6829faa90f173f05b6830fa890f1fcd3e005e21ee10e0caeac43c7b0cbe360da2a443c5f9419897087a6d5826faa10f08a50ef75821e10a60cb306ce8254c3eba0ac305b18f592ae0f36371eb259c1e105a7b06a383daeec10a57b07b98382e6c3f4e2c01335a5cc1e18021edd06cd8361c144e4d9b064682a34176a17b5321e5941e10a6410706aa5e41e3d120853054a83054142a0a49376e8254a820f163325c45f81eca1a0b38af03c21ec144e345d26cd99432ac0f1e3b058382f1c3f4e17d51916879942d920d550f9482e743c2a0cb332ee5b01e1b4608c30561887c2a80f57352f8d5901e1a3a09e30fae87e14173a23f0a403c214c3ffe6579311187db413d6161306798264c1a360b63110a59fee13f22c153f2d5efee11e61df3067982fcc13d60aeb375d58fee3daa2c0105d387e9c18ce169b05cd8316ceeb965fb86cd90174a37579fba29d859cc3eaa0cd50f6a8375458020b730bb982e9c2f4e1fa704338319c2d36099b05cd87e6c18b617db0bdd823ec194e0d9b0513825ec1a7650fb0b669b5ec8f7a58faa27dc28a4988178fb8f66826fab1f75b3d347ddf7ac91f770330f66820faa1f76f7b04e78377cfbd6401b069f5bdee10021e8929bd87d4419a208490b6b834dc3f6e1e01058095bd2a6f75d7b066782b7cfbd6649aaebdc2be4eaf56d7b86009e5ec3db9757b860087b74df76497b3cbdc58d43c6a7deb37ad525ee8f7a5e7b0ef89f7acaf767e7b841692ff2bcf7767b3ef597eec17ed767ba33d9f7acbf76173ea33dc5c94dfc6627b196892ed4cd227fd13cf8589eebf7654c1282182ebca8f6083f0fe69c0caa8f71edd045193e6c19de0d230b179b37488961f590f9c82de4ff7708030b9157eee105a5b3cb7ddc263c2fde7deb364d55eee109e496d05fb51eee53fe54babdddc597c179a507cb5ddc262c2f166ff5067982fcc13d61f1b3520576ee75821f433f7a536ee3d8616b8baddc24749bea2c47056e516ee3c560b2b0679857cc2ed60beb3d86546ee153635c51f8485a6c1b527798b75dcb5fc2db94ebb8f448214c1aaa1fe5040a8292412a60a1d364252aee3eca4b88b95dc7a2c17e6091b0bc991cec3f255cbb842782f34149d4cbb8b929ecec121154bb858382f1c61c20cdd06299db7478220c73130e542ee9b365efcb05dc30041b36087b06c38289ca29a1f4126cd9148c1271473b850989a3af6770c8b0f458e3bc19e60bf3048d87e4c6ede3636be9dc30043dba16350f1a87c3418bd553b8f7c828baca771ef92b85514ee18021edd3ef597b6c3fd208190b6b8263c199e09cf0427820b4ac7675032e39558ee2fb208010be7877e41ae64409127f82e6c10f62c790baa87a94114a0aa5047b82a3c111e276f06918c51c2e1e73db0b2a87a5494866b9b055083284cd3657db0fc9897ac2f2557db860d8246c19e60bf3041587a2cad3654f0b9edc214c18a6698305279f2f4ac020d7905bc87f4c2f220cb304398254c19ba0b6304e387e4c2d3654c1051d984342d915edb8f449c36c10920d370fdb859dc3e6e082d256d9cff411ad4adb8ef89eed485b60c2521f550b6e3bf243eb220482e6c16ee0d9b043d8361c144e276f26cd8306480b60c8cb86dc30043dba77eb24ad858d43c6a6f5ba1868317c3bf23c98abadc7c3479321e8704c38361c170e0ad50afc85a6c13360b9b0fcd828ec174e0d5b0b6d82f1c61c20c3b066e85a243c523ab8a4addca6c184a) (ReplayFast.packedGroup 6 0x17ff06c19f7ac2eda096d0487831fc15126b092e8e85f6c173a0d5105a885a6c3e8e24690fd0829b2959f1df92a8b85ffc1b067deb0bb6825b4121e0c7f226787b54c99f5bf137525133e4f020b9b06cd87a94dd4948cf8bfa9025c121e6cf70b589b83cd29e1e8706c385a6c1736175b051d85b6c178e634f2d5b85b241baa2bc4b1a7c30042c92654f05d091acc2ca20dd5069482b72ca9f24690b2882d4413f20850b4a7dde3cbc9e1df913c09d10417361747342b5793eb49e1ea906d4833742f8e1f9b0f6d877e41aa15a4f860085b241476163b0f1d85a6c13360b9b04ad8336c138e0bdb06cd8337415ba7f8f06c083184174246b30f86859442bf24cf6bfc7c30043de21f410bd68cf22ef1f16730faa833543daa0dd50bff85c94a31e169b066d8351c1aa20b51235987aa4e31e16c90b1d8266c3eb60bdb0bfd85bc4fa460850b8c7c28a4d0ad518f860082a6c1bb60a3b04dd859ec3ef60bfb0fa38229c851e16c9394787d0448d26436b947c228c2e4633e530b950a3e10021e890f9487aa41b520d51056d85b6c13360b9b05bd82d1c2e4e087b318787c8411e21f71063f857bc16da2125395d8306c19e608f304c5826046da20a4905e882422c61f0c010fa09783cea1e09f13e91985caea1f1fad067882c34927a0c01045185f0c115a42ed049087ce414724d6d05ec5783ed06e0c00b707c30043e0657f7066a87b541baa420f0b2487aa4b56e0d51311b94edcea85420fac0787a1c1b0e169b05cd82a6c2eb60a3b0b6d8bb9461c9580f8600988dca76e1f41054d94c5c628a169b055d85eec13f647b7059c55fde180249f70b249a7dc191a0c612efb85a6c19b609c7056e834a4b3ed5df786ed891a43de217ad066e85f1c3f361edb2cfbc77e416a169f7a2f38361a93ef51f70efc96adaa3ef0c0105468323418c26af70b4d8271c19ba0da90bd685b243de226710b1d5abde18020a9b051d8321c3e8216c921eb8788475216cf78efc953da99ef164d0f485d3de85860b46aa7bd79dc15361e9b06cd85a6c13360b9b066d87a1c1a8e09c70bfd82a1c118e1e3b13c08354416a216730faa87b542f8a17ff0af793304baee0d29051487cb2baef23550b64822bc1b2217a9067c831b42eba0c7f05fa82db43e1a0c8d0b2687c0c9f361ebeaf3bc3004114660370b3987d543daa17ff0b92992dcb56e4bb70fa0988dcdf6e1ebf219b8336c2d360a3b045d87dec17f608a73d5185b242f8a172304349865c173a15ef063f82db49f356fb786009eedc1aa21fa10f5a87c328f6f0b8506cc5eede15b6099b05a3924f2976f0c0106c09b6daa76f0c010f8182a343c420b2127c05b6de836e0cdb056d85a6c13360c870fa382d1c2f6a08ad05969c25c14ba0c6ca0dbc300416a21e210510822b41a8e169b064387d1ced2e2468ad5bc30043d0e098706c385a6c13360b9b05a385b6c1aa20b513d518788484ad64b7860085924d66e1e8706c385a6c1736175b051d87d1c158e16db05e38bb941aa20b51042887e841a520a6d398b5acde180254370fa0988dcba6e433786a882e44c2e55d37866d82b6c3db6169b04cd87e6c17f61f47056382d1c2f8e17c50af7924f4d0ae0b1d0f5f837441162175d04b798f5c14da0c7f05b687ec4e57669830b2a82422c46f0c010f81832343f420a6106a88d1c41a7154378588990de16a20adb04cd82d1ce06d6837854682c84167170378bda82c741659603793c082e6c13b6087b0ffd85a1c1b0e174706639d55c2ffe0d730b929cd5cfeae65573ceb58f5e2dea085ca1ebc336c3db6169b0fcd828ec2f8e16c9066e82e74bd2d79d78600924f43d7e52d706a882d44fdae17b5212b5fb5e18021f413d5185e841b220b910b4d87f14147216c919628256c2f721e90a96bc300411460cdb0f6d85a6c3f360a3b0fbd8229c2f8e16c90b9183374173a17a90fd4831fcbd2e455721115fd5e18020b6d063f831b414da16f505ce87d042f6a08ad3a208288471817357860087c0cc6af0a8d0646834e416720a61059087d02eaaf0c250baa9e55acaaf7441342b5155ec32e1f40bcabdd15c1476169b066d8354416a26fe70f8185ffc1ae608a50552857bc12de7a57057c9f15af4af0c0105b6831fc14da16f5058687d0484af0a2104565f15e1a46698304578cc0c3d7d7457b14b85a6c3ef608a7394b9215cd0af0b1d35a05215e180208a30b6485c8ced2e1edb0fcd85f1c19ba169d05ce85ea418fe5e970fa09865c927a1ebf24cb87c0c191a17ff0f3a8229416da327f0af787dac3f6216130b79829ac135949978bff835cca32f0b6d21115865e19f208af046c87de2bd2f0c0106c082fd46791769786008354416a27aa30bd4836443c420c6d34de5ca5ee8827c970b6458a5e19b609c719c05f25e180278970be387e6c3db60d5105a882884f5457897866e82e74e12e0aa505585c25e18020d8106909a6f2812f1df10f529ef9c2ce61f55066a837542ffe61172a8b85a24a62e5d1d16725cc5e10ba175ca98bc2a6c1b36169b05cd8336c3c760d51227d82d42aa2f17db041d85a6c173616db06a882d448d661ea912345845e151217db0fed820ec1876169b04cd82e6c3f360a9b051d82fec1ab615fb0b6d82e1cc9fa17c517728354416a21ebf0af7822bc3d9a1e25067c9bf9c3e0667e704b783614170a4309064c858c43d216fe7860082a34191a1e212bbe59f9eb3fa480727cd5ef9ed7ce1df924305af9ea3ce65e70b449679c2d121df916729d1043db616c90fcd836a46f5d65e7841d9179e17361df913c05679e1476169b066d877e459c951e7854d88684a2f941e7860082a6c147651b4b773d888c3d9a377f3dfd827ac2bd60beb32bc833cc2de615f306658272c2ed61feb068d87c2c12961ecb0fe585bac19360b2b0b9c877e4c1ce5b66b873c7ffc3d4a0c0eb073c7a94a4b60aa5057b92e242dba0b6304c98284cddea0c3cbdb3c7be41a5d5b67a9b38355496cf085339b3c7d94442953678429831a42f2a7b2720b3964cc12da61673e9392e2414a6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa330f0e6a0063ffe7ffee400c5b74187a675d1382823aba0031edd0fff82ef411860dbd35ff9fffe12e624b9068d833cc3d56096b06668e504171a16110f0e5affe3d1216dd23839888ce18209eb0af582fac19e616f30af98222c3fe609ab064d82cacddfe0a4905388584418421f8d063e820a49d756eff8629826c43bde0b1325c4859b410662c18ad7fc784418416aff84009c3fc2db972ff840085b7412e624b9068d85c6c19e609f3064587aac12d608eb31bf858242d6250ff387fd25fc130150ff860085b743dba08c10f9a87d042c1a1e7506ba830f4177a0dbd37748580c1a46166105c8832bac6ff08010b6e87ffcd2fe098104e082f443e6a1e1d0b0687e341aea2a40b4bfc5b7492ff0b75202285832a2ff663f046b585fe1b3a0b151e485f9fe9cfe0aeaaf3fc29e482860a50a73fc2fccf21a54c2ab3fc300415a21689066b5e9fe18020c53056885b44116e16891d628c8a4f51617db04b685a6c3d6e0ba732cd591fec7f6659ea23fd39b4f0ff17db215f830ead0ff16e9200d521fe1b365e06b83fc360cc85d507f849f82f34157d407f8bff8228cf85e442f041687afc2d9a0b3f06c196d7412da0c7f326796fc42fb61fdb061d85a6c13361f9b051d8221c168e0c7b06938310c937e59ef059c526fe165a08ad062e9f024d61141bf860085f6c1876169b0fcd82a6c18f60b87069c9783cfad95abf860087b742c6a1e3505af85b7c8d5d42bf8b4d87e6c104e0c7b339f532fe1536085b0b4d8316c2f761627339f562fe10462d24b45fc25a42ed216c8b85fc214c12ca0d55050a85f9412a632ef0b6182d8c7b620884b39fc7b74a232321f059c56cfe3c560b2b0679857cc2ed60d1b05f59baf2fa7f098b05c585e2c19e609f305f9827ac11d61f1b193f9baf2d27f0c010546832341a4256f0b09fc30042f0e4e7d062d8248414f60b38bb1fd16ec1aa9563f99a096b4acc7f5a3f231fde8bc1b061756ad1fc314cb2be09a50432831942cca1e8f054f85a7c1b3e094905a487e7c1ae60d830f52960feefbe755f0f0f96d7412da0d1f1ddc9ff7e160e6a1905cd834c4feb177df86ea9812c12da0d1f2d6f87a34c44609eb0af5833cc2de6176b0b759e77c2d360a9b37529577e18761f9b063d9c49af3bf095b066d85f6cdd4a0a890b4487a6c16e20d3105988266c3d5e1f5b3eaf859e410a27a9f052856b7e3dba1e1f048e87f34b3a65d5f054d87a6c1b36085b0b4d8266c17360c5b066d85f6c188e1f5b047d8211c2c4e0d51054485a242d1a0b710598821443d5e16793eaf833cc13d60da3041185d0c16f2094d066c982cafabf6b0d0b6e5757e18021f4123b6907caeabf091d2d4f9c224138e796d05e35657ec33e63fb060087a943bf2659f2e8e95b743e060d83228e97e7cb0be0a890b44878c41a6241e70b4d85eec1a720b39043087d041b360b9b0f1d85b24fa0a1ea9324285ee414a1585f8bed830ec2d361f9b054d8209c18f6704b356a57e7eff3265e932679bd543fb6083b061d82c743c6263f919168266c17361f9b058882244cc1216bb04438599c18f66898b2cfc7a943bf2700cbccfc78ec178e5c2eb4cfc347418ba648905aa821a2c33f1edd06298290c119e0c9f04ff828f41a7a175306699f27af53f08b90f4856a7e3d1a091d3fb752a7e3eba0b9d05d685b243c62172cbe4fc77fc1ae60d83317782afcb6ba59fd04b687efc180208a30f5297474b7e264cf0bed87f6c10760c3b0b4d8266c17361f9b051d822ec137616070fa38269c14b6173b0b5d8301c110e0b470f5382c1c178e0c7b06938310cb03e0b1d224d85b2412e20b9d2e0f833743bf20b39069c967bcd43e0ba9068a91e14f3de0bd8b50fc21a497de17d506289ea8c3e3227710ef25707e18021f5506ea8257410d20b513d51858841671581fa4f787d541baa601f17729390ac03f165d25f78300416720d392cf7832b43bc67def064c878943e820ad904f752fbe3c620d313e0485b24f5460868bef7c300412c61de304c98326417c61f4105b89e7be14c2166cacf7c300416421674a4f7c7d743bf20b9d059c834e42d921e313d7785f542e52246917f78236419297aef860087b9415ca694106cc82c84195962efaa779a8bc3daa0dd50fe696fc4c9fa64ceaa77d18bc3f7d64ef8fea82c5c171e081f05af85b7c12be1fdf06c1825b4f3f57f6fb63787c0caede7aaf06c185ffaaedf0c0125b785f84182253af06c187d5a96df1edd0629975bc157a0dd305e99a8babadf0c010f6e945bc2c6a1e35040f82d7c92de0c5f06c187f7a92df0bcd1fdc85c32a2df566f2737979bc977a0a3eaf37d86bc143e632ea737c213cb9767d3cab37c360cb88217cf0bbf87f3415ba09c705e385a6c17360a3b041d87e7c92d96c6f862995ebc3fda094f06a78357c16be097f05bf836fc3eba0bc705cd8361cef5e0a3f3ef5825b42efd77af85e695bf2af5f0c0136d785f84182209e70b8b8265cfb5e53af864b87ad4179a2ee0bed7df7ac12da1f56b6d7d06bc3d1e0d8f0ff78207c2d3e0b9f068f986bc143e7deb04b687e7ac35f0bcd3211506be18021edd37979c2bcf55e42af0b1a878d48d5f7bbb062f5eabe3dba0c5306318598c167e493d05e69d3da855f0c010f6e98cbc3f0216410f9e8213cb9761eb5187082e6c2d0e0bf52bad5c2be3dba0c530f218350c127e0bcd3a115bcbe3dba17f5339782af4d45d672fb59787ba4171e1ecf31975acbeaa5e1fd50bc78277cc65f1fcd337582e6cb686083b056a9d6ec2d11552fa71787f34cdd60add05cd8271c1b8e083b0ba385a6c13360a3b052385c9c8a254e2f85d187bfc18fe17ff2317c25b4c0957a2f842b8795ca8596a2f8f6e8314c197a1e4306a187f34e9257c2f8fe6910bab85f28290fae5b0be10a60995040a9e20c12a5642f8bb6906aa885f1edd062982e8c18c60a630b318798c2da609570f3b87b3c133e09df0f7f858f4167a0b5304699233c167e4acf32e7877e44f0217ff05cd8360c10767deb0bb69a5f4121d65cf860087b541baa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d533be635876ac24bbd3abe6d5861baa677ceab0c7ffc11fe16e96cb0695863ef608fb0b4d8266c2c766296ecb0c77e4f38599618552836643c71a9618b4d87e6c15364ebcf8b0c2a6ce9e20a890b449479c1baa5316e0b0c5d7417aa0b5cff30e39842e6e081f2d5f9f4ec17aa349936fe6398618a6b8610632859943c6e0d8f05a482b4c2dd21df92a1187b5483ba0b9b046d85b6c3d8e0bc72abc835443e22ac610b4d87a1c123a1eb50bae87c34a04663d704286b18618020a9b0413a11843e824d9b0bc385e8418b60a7b069c6118615360827311e6e18618021edd79d085fa43fd209d70fc0824f4123a1eb57fd082f542daa09d514ff9b7f3ff436e7d05cd8276c10f60c530efc828e43daa1ea5055282b74138e0dc70b4d8266c3f0e0a470b9385a34a3a671f1114c82ccc15622488f9d0f4e842dd26ac2e9d0c5ba4eaf993a1b8198b004c4b5a3a1864591304151583a1862982f1c3f4e62871870676862ee62c0104ae82e9c2d3617db06a385a9c2d120b2d05988778b8b430b730bb991ef3f34317f50f11a4683b3431ea512ce6668618a60a9b06cd85a6c173609070fd38b004652991a18fffbfa84119e0cdf3025823fbfd439ea104e6a128549419ea1840085b7410a61fff56508254c1a360cf304f59f7ac3dd209e90af482fa4171e094f05a7b2a8460320c4ee550c7f34e06682a116008323c3c4a60dd0f5292b743eed82a1b8198b005d9421f770b9292b73d9430ca51c0f6b2862d861f65040085b74fbd609e90ef4827346c91a4a184009ee042db984a18429832ac79d20aaaec50c2fb4e01998a18f6e8366c1076087b0ffd8289c4d52bf213f03835c415b20c031228889c41111bf218f6e8366c10f60a2713549f81c1b7a0ad914c06dc862bda700ceb90c7b7410f6644b14c0988338e431f0306c185a0c2bdaf3210b66b2c84d0fe0d3ee590eb48415f26fdcf990c3004a97665fb05cd820ec1776087b05139912cd2fa1689069c9f81cac7dad21c6909a1fcbd898d218b3c9912c17361e7b067d82f1c3f4e1f39343f87cdc112e1e3f060f82be4fa7e327f0bb587dac11d60aeb067985bcc13e60bf305058792c2d961e2b044d8302c1596171b0ef985ce410021e8904298314c99361ec304118788cb81a09530f64820cc3eca0a490fe99e50cfd561f1504c085b841a4a608705bc8264459de0c3f05cc823d41b41ac21857cb9083984309150bea8c8b42d9217917720650863f9a09bef210efb04cc7e517f06878339c3dee0a0f0f07835cc1b0679fb0fe685fdc3bf247073111827ac2bd60beb067985bcc2be60a2b0bb58346c2dd60c9b0595bfb0417360b0705e387e9d97820d950b4992e2418a60833056187f4d03820932e5e0e37042dee93c104cab4f061a466ee6c9e0ff7041aaa1e650bea82454b039fdc1842982f94ac0e0a1504a982b0cf88e7906c6e0fa7056b81f5c185619faab6b830c5305118348c3c464b891b1b833dc10664ebb0fe9879946ce9e9c18b6e8314c2f2a0a230f1192e24187a36370419976ec3fa681c1860e95a23fd83087b38936fb076b021f030f418360c16ee179f0aff85d5c17fe32790bb587dac11d60aeb067985bcc13e60bf30bf98322c3c561eab04b585fac11360c4b0b1582e2c2e361df31b68892e465a208010fe6877e4137ece4104c087c8596828b810f44878ec160e0bc70fd3b7d043bde0bb10b04b43043e520a490be88372419c64ebae860c7a24f33e16c90b4e87b24149209910ff285aa3be831e890422a1d05d682799f0b6485a743d92322d052485f5413220be50b5461d063d121eb1052487b242d92eb41868a8348cac0dcb41860085894124a1def06b7a85043e820c99065882ce42f761fbb043d85a6c13360b9b051d822ec3e8e08a705d38259c2e760b0705e3ba504f33e16c9123483174abf1e941845182e7419e20d1577209977463520d133f8a99a2342830a9b0b4d85eec1a720b390b6c958ab3c8308b10b947b906173a0cf177c07390611821f35452082a6c1b36169b05cd85eed4f0208010f448270417a21fd10524835bc3e52b380c520c30043e828241041385a6c2f760d39046c9ab530483c78173c082e6c3c760cbb058382f1c3f4e90410b12824943bde0d6f3f0382bc5280217bb0fdd85a6c133615fb78208c8b4163a640733047c1062d927aa305ce8ebc320831e890b0485ac55f020a490f6485b24173a0d9177c0da67c3eb9af819e30826c43cca1def0bea8348c122a0caef3c0c21ed4f039401059c71e0610021e8904e082f443fa20a4906b787ca567028b8185cd9912cd5a9b381862987ffc3c760bc70fd38799cf33e16c906ce8c8b43fa6083304f19edc43c3a17430fc66d606f45e79fb0bb69f21c16ee15ff05ff820042dba1fcd04df904b49e4652a11968877e5f9020ba70bd387e9c10ce169b04cd82e6c3f3617bb0f2d8366c144e82813111827ac2bd60cf30b7985dac3fe609ab06b585badc5020c3d05de8230c2e6a60c70b068306416ea0981720096bfbc5030d750b0687cd4d5fd8281852a9cbfbf90316dd5580829542c4a092505049888c3bde0d6f04f5857ac19e616f30bb587fcc740a08010f6e8314c177a17350b0682dd4130208c14a00b6c041b7a16d9538082a6c3d360d9b0b4d8266c173617bb04fd8271c1ace1e3b0b1c985fc3fa616e5320369c06c18e17bb0b4d82fec1a462f60ed80c209c2d3617bb30636ac0610020c010b6ea7804104e0c270b1385a6c13360c5b066d85eec118e085b5b0082774177a08c30b9a9831c2c1a0c190f3a82dd4130208c1540087d04c44615eb0ef585bcc13e61ff304d5835ac2dd60a8b720085824184216b105089affc14a22bef3186678061002860104c082dd42c1a17355b00c5b754c0224b9276685c6b4c0316dd22909888b0c030801050087cd42c1a1e7506bab2004177a08c354009888c2bd61deb0b79827cc3fe609ab06b585bac1516e4010b0485ac5a0021f470b4d85eecc18e9401860c96bfbc8030801042987ffc13820bd10be087e342cfa) (ReplayFast.packedGroup 6 0xa4b1aaef82a242d121771059885bbda7a2086ef458c7f342eba09c705e385a6c17360a9b041d9ba9415aa4702e058c7ffd926208ff057f87e5c2e9e1f1f0faf9f7ac19d21e6d04b682efc3bf21ea52df897474c99e17db0fed820ec2d36099b05cd828ec2cf6173b0b2387ffcbcf208a31772830b55a620a510bc8b6f842d920cd53f026b4c618021f110548832443e821f390b6485c548ed9a5318fff8303c101ec930fc98c7ffc163ec9310b8f664c63ffe09b705dbb24c7152216e90629aa8c4134a08650632859942c2e09170f1b8363c103e169f05cf82524169209f773f0a58c411f29a30cb18d812c12da0d1f6d1887b54139a0af92c1f768c63d4aea30cd18c2734cc7dea31bfef985b354630af97818728c618a60d1d058e88b23646308010b6e8288c187a17350b0682dd4199a0981068c82a142cfa09c10f758daa44741f4318faa833542ee62c0105d385e9c3f4e44870b4d8266c173617bb06bd82c9c11f60d9b38c57c0c713a20ce7046b8243c15ce1ef70b07823dc19ae1df773f09e7ecaf0209cd74e885fdc8e0e1df949e8ab844184a0aa5292d82bdcc44609eb0af582fac19e616f30af98346c19360b2b69e8db0bda78193d1860087d5419aa1ed516008a124174e17a70fd385a6c13360b9b0bdd85fec1b360a272063908741a4a1f41057b8326419621f850af19831bd3a31fcd54e8c77e4f4666a86c4e8c300565a29f5105a085d0415a216d10b1b829dc1aee09cd73f0bcb443f9a0ab73111827ac2bd60cf30b7987a94ae661df90bb585bacabbdfad1862985f6c107635c10b4d82e6c1b3a0ba72b207cb463d4a7a7ed968c300412820d410bf087f843c2e165705ab82735cfc2604b04b68265dc9a20dd5160082e9c2d360cdb0528793463bf290d10fe685a5cc44609eb0af5833cc2de6176b0b7587a9414a216db05cdbfb0321a309517068c314c19b61edb0b4d87e6c174e17c73acd67d47a2a2c951060087b754aa21e35069a826f42dbe08410f20878f42e7a7deb0f36993bc3d4a08a30efcbea458d224781192082e6c10761ebb05dd821ec124e620d21f882a2418860d3b0bb882ce418b60bd906cc8319c8bda3f0310ff69546139a604b0f36830043dba1ea5331f87fa4159e2960e4a8c7b742d7a1ebd73f0910bba2a31edd062985b355a22d6510b5e87af418c60a630b31858f4167a604b0f3687a943bf2407eeb28e0945b8a21ed5160083574174e0c673cfd85a6c18b6096d0bed834ed44a20c010f6e858d41a6a1e3d4ed068946b2be43f10f27609463dba0cbd055eb2a43b8a3ac5104c785fbd9521ac51860087b7560a217e90ff4824f43e7a604b0f36825b43c9e1ea50efc828e4c41a0c7b05cd87e6c3c760c3b21f86c14618021edd6548858d43c6a0d350f20878f42e7a7deb0f36993bc3f9a165f2cfe9888c13d60cf3066585dac3d4a1df97d48b1a453322167941c8828ec2c761e3b0b4d8266c173617db06dd988341512177105ec60e46114643f10bed87f6c1876169b04cd87e6c13761f4705a3831ec1a4e0c43069c82f642ee20a6d043683174953d9991851785ce54d220daf059885a242fb61fdb041d85a6c13360b9b051d822ec3e8e0ba705a3b3084115a172d04778258c18ba1e2504c982f8c3f59a691a98685b738d2309076d4882c1bf52309c705e3b6a462d360b9b051d820ec87e1ca91f3f0998fb1523089705fb824fc116e084f062f82cfc143e0c970574ab24379231e250692833bd31420baed648c77e59122d8910f6a8b004174e1fa7063385a6c17360c5b0bed834ecaf75d8918f52aa2443cda73dcd448dcc9cf3f5c8918b66a42443cda63fb0f529c03321231ea5347d8b0050221c0918f36968fb01233731040085b750e2209e90af482fa42d9e1f8f06c1b9c442e4a176d39b179c463eee6bcd0f369a3730e2316dd0429a74441b06a311041e85e8c3f4608630b3b91bac3cda176d331f8783b4623cd116e88857dce01a1e6d7cd0774462eda4ddcce88c34fc10becd10d688d18fc112dcd11d70887b7411720d230b1787d64122ad11105cd8366c10f61ffb3225b5c8414720c0335a59f48c2d3616851d19744463c761e7b067d82c1c63526b82c088edc8417edfe118b929d8fc12469e11bc838588c6c6dae1186c19c1fcc0961e6d04b6998fcaf02ac212a5d82e6cd50e17f73111827ac2bd60cf30b7985dac2dd6fec0f908c93fcd50e09bf245094a849e4632d17e40608463e061e83193c85dac11d60cf304f98792c2d960acb0b8dba04530220d23065782454c89617d505cd82b9446a99811c808a5083d0230907058385a6c17360a9b0413821ecfc0d9011842987b0c1a460caf0b9c87d64122a7eab0f3287d942faa24dd04a98241c1966169b4cd09ad2bcfc31e6d302569f8613da687ee3f0f1c85b14187e1eab082afbf7c30bcd7eb06ef862f9a289eedf0c3004172217910fa0bb3842d918be18b6e8214c2cd66a2d0f3564f863ffedce1065f68f863ffe1ea5045282a942dfe0c0f0f77831bc16da6982e6f0c7ffda3c20c0f0efcba784e1ce65e9285d87a1c170e169b0fcd828ec18765208f4f0c2a6c2d3617db387382a24a62e1688e8f0c7ffc3d9a6223279191c1c2bd60beb0b79857cc19360b2b0efcb9b84114a0aa50f77831bd2dc3788325c479b863dba41dd05cd85b6c3c76c2e1054d8216c2d360c5b0bdd87a1c2c4e4d9b059c83234151a16fd308c70b863ffe82e19772979e3f9c316d504eabd383b9c3e7616670673863df2704af670c32743e625f58e670c77e529c2f4e1a0ee82e6c3c76684aca70d0774173616db59b0b0d8410b6169b062d85eec3d0e16270f6e9366c151a0c8d069c826d4db35e0e1854485a2412621631298b9510483cddf619b6882db413160cf3060d87e4c2f261fe306098d8eb2ec370bf059779d8615aa16d545b082a6c10b6169b062d87a1c2c4e4d9b0f5a82a3316c35e7d05cdacd862db61e3b06008354481fa5578e1b0c3544cd465578feb0eb5841592fe60eeb0c2a34191a09b5308c6b5871ac2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88f054787b3543934f2359049888c13d615eb05f5833cc2de615f3068d8326c16566c2f3c419941c9c79e6c9b603827ac2bd60beb067985bcc2be609cb068d87f2c19360b2b385f7cb26b97682c8d964c23dc3d4a082d7e6478b262f9ec10904f68213b0593fe6105277f3262dd22960de64c7b7418a608a3059985df42f85ccc98b7e836f3199308b74c647d32614460aa3061e85cd42c1a0b755400826030993169b062d85f6c10b6523ccc64c77e5c491e8c984d89fba351930b5106a88bfbcae066fe6d864c7ffc3be2d9490b6685f34197e470745f0967f419d21fff0b7f9c39c3bf2dd494ba4921fdaa9275f4cba4c7ffc3dde67e727cd831bcad7a0805059887db42d1216130bed87f6c187609930b4d8266c3f3609630413857ec9b3643350bc2775263d121fff0f64829256a921eef0ff2b4f036a9321f56aa4c5f6c1876169b0fcd82a6c104e0c7b26cd9f81bb293fce10f52974743bf2c94985a883545c2921689054494c5c59c9e1498bed830ec2d361f9b054d8209c170e4d9b37f37b9266da28a48d724c7ffc2c7ec1090b7f7d92618a608a30fb987f4c49921766d324f8a2411edc64984168213b0c9317d976047e92610020a8160848225b349308010b40b04243e6dca49854a9238314930b6d3b2185c23649362230f669ecd4a80de249ee2485e3c2f9ec1090427820b48f75dc498400b51243d020b8f05e7b0424d0fe1f8eda24d7b7410a5d449fd44b1a25e0920bef046f87b7c2fbe085f06b98360d1092176d057cbe6831093659f0afb7c12723120d736084878fc112e1f37069f8307c15f25ec50b3c9326da31217250f66822e4fa7e1ec31b68a162417ca0a9561c487c0c64fe644b0bb5823ac17360cf304f9879ec19f616cb056587ce491c258bf067770e26f3f662232d9f9b21c13d615eb067985bcc19960a2b0f6592384f3020cef2b03830643eb23260c2c4f662464fe5b3f3cc37662610a6176b0475833cc13e61e2b0b8d9cd9c1aa9d189c24482fdb2313175705bb857fc17fe179f0b9f8273415f2ce890691a9a24195dce89db4485e0d66e26ad4db44de7ec1ada6c877210bc8434d138489068771a263faaf909062f7ea262feaaa88dd44c3005e5121edccd44cc9fc77221e2ad544c30043dba687f7944c58d43c6a430d1e4c64a263d1afd60f144c5b75091217dd0fee8333c15be1eff0aff9c0341ae6c1090f8182e0c3c7ec7e1322582e6c3c764cbf223f612261002f0890f4087ba4171e1ecf35ee87e3d1113c10905e77c2273212bf090fea85e3c9b566bdd052f8217c1b9a67dcdf84c30043dbadb090ff4820643e7a2c79043d831ec17361f9b061d85a243c622c81230687c55bc11db09ea849af742fb2700d0f819912c173616db0f1d832ec3cf60cfb058387b1c178e0aa70fd3bb4233a1308b963907b4268a3a5f9f4084835cd8e42f4715bb87542618021edd0b1a878d41082b9097c84f04243fbdb909862f90c34aeb599098f6e8314c2d7a1ebd06318298c2cc6095704ef858f4167a407ee084c5fd568e181098fef9af75d812173eef04c30043dba1fe9040c8590458f217bb063d85a6c3f360ddb051d87dec18760d7934be90fc42f2215f0f504c7a2564120a4904d8a8e842c11b2098bc591c1c17e61f1b125c688262ed608eb0679827cc13d6171b125c9888bd8131fff7fb8830942daa1ed505529421cb8820b770bab82ffc2bfe16ff06b782734100216dd6a78a6dc43cda78875df8825cc49720d1b0b8d833cc13e60c8b065587aac12d61ef304758cb4464f2637f0b0482ec413020a230f9a830f42c1a08c354006efc7b5e2cbf106068cb4415f27bfae5f8c20043d120853057cb23c5bde21e83193c820342ed61f6b0575833cc2de60bf30645878ac3d5617eb044d8312c3be689f105b282b0c7d024ebb0ff2828cc14921f8d0be8858445e0989f1840087a2410a609530471820549d760d650524826c43d3aa0f0ef78d888c13d615eb05f5833cc2de615f30bb5b5bc619360b2b0b6e8288c97120c3d05b287d8c9d75daf18b6e8214c13160b8b0bc5833cc13e60bf30be5832ac13d61ef3047587c6c65a23279311182e5414461e230f51830f412a61f635918753c62caa36d104c582e2c2f160cf304f982fcc13d608eb0f8d8c9e48e85c8f1868d85c6c19e609f304f5823ac64f26ebad078c5aa41322590d0b047fdc63ffe0b770bab82ffc2bfe16ff0b748273415f28b70dbb8c5f543dca16c90bc8a31c414a217110bdc9079c51720b38cdb8df7ac64f20aeb22869a2f316e3b37156388343b66e3a9713ef587c0c64f2176b047582bac19e609f305f98322c17161df31b688cb4598e20d6f4cb8a08443bde16253f3f82c24d4da0a7f0676b89c332e32c012a2587e9b52e31e6d06b69b21dc4e216730faa8335458020b730bb982e9c2f4e1fa704338319c2d36099b05cd87e6c18b60cdb0bdd835ec164e08fb06538366c144e097b069d8bb94890e644b36c3975b43e065c473ec3858943bdde271df609d06dc1a20d517e38cfe7c2f220cdd056e836759461ac718af6998fb98e309252f36631c6b4da3e8cfa38c5c549909b471840085b743ffe0d7306c1b6ec43dd209e90af482fa42dce09e70f6b85a3c3d1e0b8f04a782d3c3e9e08cf0b6787b3c2dd2efb10fbb85db415f2f7b0f7d8c77c415f2b7b10f36bdec63bf2f9a0dbd8c27358122d9a10612878941a4a0c8f0f87877e4a0b9dbb1842987ffd1b620ba30f298795c1aae167704bb8273c1b3e0ddf06bf827fc19fe9db154d88783b3b6317250bb69c58c2dd279fac6d8c7ffde3620a43052b831dc199e0a9f056f879fc3dfe1f7f74d89c1fc141de9b18ef8aa6c615d27deb0f36991fbe3631fff383fa64c5f262a5317f5887d25926217b6ff58c314c3ffec0b10bf687fb42fa60d9705cb8353c16be167f04bf82dfc15d27deb0f36825b41b7e09cd7458822fc3bf20af9238387a94c44609eb0af582fac19e616f30af985dac1a3616eb064d82cad49621e25069285bbc10de177105989577cae65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf99b78d8af039f331fff0416833fbef3308530fe582c6cdd0d9799a43fb552417361e3b345f89063f733082742648589bb7331ec36524b6623d733839961f4828fb97334d9b431482a3415aa60bb0fda9a1d3c73316890bedb5ba4f0fd83998629bca6410ca0c6505328599415a60a1f6acc85b343d9af268eaccc5f643f3e0d730691820bc3df2fa9904fb82ba43d4a869960cc820b483ba0b9b6a7485dbc3c4a67e75d4c87abb83331edd0f81820b4837e697d0b44984fc151a693f054d8216c2d360c5b0bdd8589c16725119666461a67f7c21e1efd4cc5c95c531ba998b6d8354416a20b911fd48266c3fb663b2f94cf9ba52c3216cd0416a8a63c5330d2362f468a677c3216e95a8c87d5419aa1ed506ea85dcc16e62c010b2eb46a4174e17a70fd38219c2d36099b05cd87e6c2f760d7b059382f6c11f60a8704638329c1b4e0d9b0513825ed013263fb05fb602663be2cd193cfd9b21c3f9a083f2eb69888d64124f2304f5857ac19e616f306658346c3d960c9b758c87b0c9576fe10f58cc7a242c5e17397a189912cde361f3936c3829249ada0b793ec387ca417220cd90b7887c4c3bea166ce68cc7c0dfc327e0706776d467ca320bf70f52a3323ca331df1466482a94114a0baf0677bf8643f9a083f51049888d64124f2304f5857ac17d60cf30b79857cc1a36d6f0ff0cc7c0d78d1be19861285ba43bf28cc91600b46a43f4e172505cdaf24417ed9619fff4877c58032ae290b92a8864107e16e90efcaa744d90e70333cfd8b0043e06bc6946648229419dda2198b74877e548321f035e34833bc114a8cc9160082e9c3f4e169b05cd85eec1b36e41985139f81b483379fb36438f4ecb30eb2091b68b46a4d90e88193e0097b1310338cc9706882a941aa20baf7364bf1c42c5dc0198bec8348dabd1ffe9f7f485b5415d2cde905fb7bfa6ce0e0bf70f52a33243bf2f1611e3494ff32fd30c010f6e87ffc2c6a1e35040f82d7c3ebe9be98b749bd6bd7d30a9f53746afa6151aa8c91cc087a1be7d30dbd069c85c0c191993e984b2835553512763ee1f4c314c2fda1fed0b74820b564d2b6e90bae6b7a62daacde984ea987758dd1f5e986cf835fd4dd1d5e9e2f485c95cbd3177f52f4c7e7da351c5e9ccf48207c16be553b0b74aea2333d3b1e906cf835fc3e5e1ef968f499c1b63d386e95f74747a62daa3dc170f4c78ec1736c1e986cd8289c9b36444adf74c314d4dd217ed0ff69ed9d2dd26dc75934adba6138ed6e9a4f89366b2dd3082d31be79ba61ae69a28d374c5ba4ce0dc6e985ea9b7f30dd30c5304328319414ca1665054f825243ea60ad3041787be42dd2082d0fcf835cda9d2176f057cbd3a379d31edd054d8216c2d360c5b0f438589c8879f4e9f93487a35e1d1d4e984518229490fe1f5905cd85b6c19f60aa705bc85c8cdb0e511954648e6042f75f0e98f6ebb5a49f360b6d39838347c17360b5b0b6d82d44142262230f66827ac2bd60cf30b798332c3d961f2b04d5835ac2e72f36917ce82a6c10b6169b062d87a1c2c4e4d9b221e7cda62dba1fff0f489bc6c3d86618d26dd823043c3a1f8d271e831f41569ed69993fa35a458be08eac6b4cc9fc110616830bb587dac11d60ceb067985bcc13e615f30f2585b2c3c56089b05a5830ac17160acb0b8d82f2c2e72c669533487abc154a41dd05cd82d6c2db6177b0f9382d4491da0a110f48936ec11820b18d334db0bd8651c669842982a4c19264ebb054ab29a417f23e81110a729a63e8a500d0ba27c9a7fac21e1ed934c20b43bf2c16104e382f1c2d360b9b054da18a378d31e897d54879b5a3520b83193f8220c16da0a93064985dac3ed608eb0675833cc2de609f30af98342c191616cb0be5878ac11360b4b061582e2c1596171b05e58db45635217390efcbf6a42d620bb104d887fc4560a0a4961d493aec1aaa0c450442b4ea42dd2e0a92d5f99c1c2c5e0baf041f82a943f9a997120a974ea63dba0cbd71d4c2afca0fed560e1d4c2a541aca2384fed4c2005eb520a950fa283314a21a0d59055085823eb531e89042993aec1aaa08150ff28254c14922d3f040087a2417f25cf106ac82a842c120bc971946c6a62fcaa1a8e8d4c5ffc3fbe1dff5714686a63d12327f064985dac3ed608eb0675833cc2de609f30af9878ac18560b8b05e58355412ca0bf912e78ae83f55316e9040087a25b252327f0b4185dac3ed608eb067582bac19e616f304f9857cc17e60c8b0fc5878ac2fd60c1b044d830ac1716171b05e5877cc6da2b72905d8826c413020a49545483555865208e540946a2a610a60a95040a82514770e095305198364bc1531edd062985af418c60a630b318798c167a08d3063f82cfc19da082d367b6dca610021e89042982c2412120ac104c082a8546520a95040a87f9412a60a490be882f2417f25cf10449b8ca619460932d194cd7e586531e8904298c9fc2ed61f6b0475833cc2de609f30645878ac18360c2b05c585c6c1aaa3e8106b28254c78fe0a48ec94c5ffc3fbe1dff0b9fb24a613da6706c494cc9fc3ed60ceb0b79857cc18560bcb05fca78a30253085304a982b8c10260d92cf14c7ec42c262ba0d714c5ba4ce0e8e298b9fbd8a62fb21df90691b18a32c5308f9067c85be58c53ec090657618a61802e4290f6e6e8a61802b4290f6e668a618021edd0b39892e41a36171b0679827cc19561ef30475877fc2ffe1fdf6fe485ba508521f03193c85cfc3bf2082d5a14cc90417360d9b7214c21ec1b0e0a27342d610a6f3f6b0290b9f877e5c4925c4136438cb45f792e9d104df6c0a6105a1df9192082e6c1b36168706c38348ccff60caeefe4c5b342dd21df904e685cfc88120b9b06cd8361d274278faf3e4c2e6c1b36087b06c398d5bf79308017a6485b73b7930c010f6e87ffc2fd21fe90af38275c1b1e0d4f0ba782b3c1b9ed5c90f8185f3d8212084f04f6820b5f9920ad50b6a9102444c21e38eae4f8b25f3920c257e6485f3d8212c648fce4c5f3c1ae6c1090427acb25e592082d7e6482a94114a) (ReplayFast.packedGroup 6 0x1fe5746485a743ffa5ff53e867c417340a0cdb0b4d828ec3ef6540d0b64704174ac20add066e953f4163a09ef3111bd9649f3609eb05b6833cc3f7e0ccb05ce85ce4728e16c9051d85a6c19b69a0585a882844c319aa058b979b01c13d615eb05f5833cc2de615f3068d8326c1656d404fe02f0425b5f1bc05d60282dfdd732ec05e08485dfb580ba4056084a30163f3edaf8fa02eb9242fea8404ea02f0425400ae805420269017d732d5f9059f610163ffe08ff057f859fd33f2163ef402e2015500b097f05bfbae63100b442f4b0c824fd5ff236d10b92affe3400b1fff0f8f85a7c173e8738dffcc7b0c957609234f08835535ff3160f78b0877e43bfeebf9069185cbd47f20b9b041dad7e5c1c209ef0b3787894cfcdebf98f818348c2e5ea3f920df82e6c2d120a8906c39a4fb47f316db0f1d8bb9307f30c256efc87a942c1dddf98ef882a94114ad1a90b37827bdfc32a1c8dafcc7d647881d5f9862987ffd33f209d305ab835dc15feb9f9841685ba4885d99f98fffbf4e523f209a50f0b858dc2e3eade93383647e63ffefef906ab825ddebd20cfeff7cc7ffd5df20a57063bbafa43efdaef98fffa6be41ae61e55637c8585c122e1e37439c87c7b8df365f90bbb82f3c2fbedaf98fabb46a335f31df9057c830043ffecd790f7085f843fc2081104648239c13ce17170fcb82e0418829d79061285b543daa1755046aabde43ca21edd066d82b6c2db61edb0b4d8266c17361f9b06438209c2d760b7b043d8361c2f8e4d9b056e82a34191af9b904da8293417ea0c790b81a65835ef316977bbc87a9415cdf7798fab8794419b616db0f6d85a6c17361f9b0fbd8209c114e0d870be3833749b360aa50452832343fce0c175b9c87b342ef27d3f05f38db442fca93e8cebcc79442db60b9b725c735e63ffedb396edc82edc2f6e0b4f0f8f85d7d8e720b9b0b6d878edaf721fff0b7fb73843ffe0cbf48bc8303cd17ec948c8bcc5c94d096ce794f3c87c0c3ffeba797c3c87bbb3cf31fff66f09465c177dce799b688262c1716178b0679827cc17e609eb047587c6c64fef738dd3cc7ffdef720bbf05b69088c2d06327f0bb587dac11d60ceb0575833cc2de609f30af982fcc19161e2b0b9587aac2fd60c1b044d829ac1716171b0435877cddc920a2d483c7e1e63dbaa8c955f482a6c10b60bb50b4d8316c2f761e870b13bcfa320f308010fd88584d4cd209090f568364c2d5a8129056082334156a1f4d216e7dee63ffebce9417075ee63ffe0c250b6a82a94114a1ea5519c85bfc18de1eef0607a0ee464fe176b0475833cc13e61e2b044d82e2c2e368ab8c1dcc7ffd47c2cde105df776e61802cf390ba882b442da21ed10f6b82cdc2f020a410f24835255372fe61055b7e6e63dba83a105cd8361c144edd60d4dcc7a342dd21777575c830941a4a17250beb8335cacfe2b290fed8266c1ab615fb3f0487a435d738eb90f66acae31d73327f0bb5823ac19e609f30f158226c1716171b6a5c87a94154a08a5066b85f5c106e8ab99b689b0bc46b5b2b9a383bc2e419ae36d151049baec2bd60beb0b79857cc19360b2b6a5c82a94114a17d74b70820dba973e4b905cdaa2e3c9731edd043d8361c144e4d9b064682a341a720bb536cd6a2e616b616db3d4f82d43e1730c89159485f6c3fb6083b0b4d8266c1736175b06ad85b6c3d220d51769c821439e73873956f49716bee731ecd5a246dce63dba0c530451821cc12061722e39cc366d26718739851b87a3c3fdeeb98ed9cc7ffc3ece16170bcba4a255bd249033d1787c0d7451933986c38289d9731a3398fffbae643e3e93e0fe9cc7ffc2d9aad39041685edbda731ea571cc6b4e615f21fff5a9c820b42e3db5398fffb3e64105a1f7f0bcb87e5c176e0b4f0f8f85d7c2dfe17cd06b9832fdecb2be39061285c941a4a1e250607831bc3dde1df94bcc6f8e610a61fff5f6c83015f7b21f03193f85dac11d61df90679827cc3c560c1b044d82e2d88720c0f067487a94442a1e890fff82b0c16ca0b6304998348c143a0b2f05249912c3e520b9b0f1d85b243c6216890bed830ec2d361f9b054d8209c18f69ce0e21cc214c3ffe36d1069182cbd90720d5505b288853907308530fff9b0bc3dde08a5243f87d641a720b9b0bdd87e9c2d360afb05fd87fe4ba460be3110a8314c3ffe083305b187f4c1b260d1305b682efbf7b308010f4485b7410a67b352a60ac824c446504304f5857ac17d60cf30b79857cc101609cb0ff587f2c19360b2b40ec8db4416da235b054a9b0bc65dea1d97bcc8254cf22a0b63050e8264c110a0a490f09959b4181217c1055487ff42ffa0da104c06876610a60a532a86607663ffeb0c906076fb663ffe0c6f756c8303c19d216a50fff877e525b2fb9926cd8348c165ebad90bddaa58418f5bad98f6e82ce4a2322c68f56cc77e4154a92d93425a73646da27ebd279164b663c76093b05cd87e6c144e345d26cd90cd3b9b30b835924673663ffe17d90efc82a950cb21eef243f82e6c2db61e3b0f9d879ec2ef60cfb058387c9c3f4ed95959049888c13d615eb05f5833cc2de615f30665828ac3d960b2b2f3c8214c18a61679048a87d642e72a35906aa9543414a608330f0a87f4c3e5216c90572822c42faa0db30fbc82de418a21f390b8c828e4bcfe85590fdd68d663d1208530629879942faa1f6504a9832cdec920d33045c9bc6c3e720a49329d87ca418a29e410b64615661336bcc90afd87e13b2b31683193f85dac11d60cf304f98792c2d961e2b05c582b2c96ce8158e0acc7ffcbcf181598fff83554bcf208530b3c85ce5eb8209530b0aabe63ecb30d1b0b8d833cc13e609eb04758c9fcc44586598400b9164152ac45906798352c1396176b05fc8c9fca98262230af582fac2de615f30f8582cac1a466507271e8264c11ca0a131e998356414020aa10618ba823c8b3c8590679b11662d9609eb31118c9fc11d609f305c582b2db731c85984c58332c2ed6327f3111857ac17d616f30af987b2c16560d2306aa85ce43fca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63fb3752b834415aa0b5104e69aa1c142256a8e8b2c2734ad499165e4948217bc2cb1fff6084ba9956cca0a77047f824fd5ccaf0250b076b996105a87e10f669530524c9b6658fffb1994116e163f051fb49938ccb1fff5d3285edd34c9ba65cd3287d253b099a65de32b8993d4cb1fff0b9b87d7c2dbe0c5f5e32b1713a4cbbc6545486499764129684f132c7ffd5b8ad7c506076099616febdc5051f6f1963ffe1df10b92a91941b2e094f05af859fc3cfe0b7f4a32c28fc13daeb98d232cdcc588cb1fff4c3282e3c169ed865cec287e3b30cb1fff75d282bfc2f2e1f1f0faf858fc2fb2dba5193f85dac11d60cf304f98342c2d961e2b044d82e2c1596171b1b68b57e43cda1df95dd282a94114a0c6f499287bbb774bba25685276e97638a1e6d42027ae962fb2aba5f1d28585c162e0957044b85ba5925193a5857096ed3c74b1edd0629ab6942d7a09d3059f85ba4105a862522176b6962dd288a551c2a0e643cdab1c5629287c0dfc32176b0475833ac19e609f30af98322c2d9617cb0f158306c11360b8b0b8d82f2c6da2bea50efcb0a953d49bea58452827b419dd9ea5e852833bc175ee811385f858bcc8961f59048a82e6c1a721fa70bdd8b0042d3617d5057d82fec3cca1ff92e918defcecda0be30b588364c160a0908e152c2a95a14a0cef6c52858bd194a0b9b06cd821edc8318ca58b6d87e9c580287110b668354416a230b90b4d87b34cd46083eec52d912c3eb29971314d82455110988a5840f8287c13daa004e852c7ffd9a4aed2558e2b14943e06176b0475833ac19e609f30af98342c2d9617cb0f158306c11360b8b056585c6c179636d153f0831bd264a1eef243f82e6d2ec21fff5df0b10e4197d93258429a99a586520a950bf2820542e72095305b18b4fbda4b1fff1f3f85d7b9a4b1fff0602a14946da20b8b04f9823ad724ac525993fac7130a4b1fff6c92ae4974fc2175eec92ec71464fe176b0475833cc13e616cb05c582b2c2e36f62504f687ffc3dde9e250597a24a4a64d9e258fffb07a41736bbe16dcc832fbec4b1fff243f82e6d4fc2c1595df0b6564197d86258fff827b415fdba258fff831a5544a16e9057f6a8963ffef2250b74859fbe44b1fff6afc879b5444a16e90f8f688963ffefc250b7482edbf84b1fff4e1285ba42e3d9c258fff85ba42f2e175f0607aa095904a1eef0b12ba09418de16ff58e2b0ca42fca684b70f482cbbd04b92d934256a0961ae6eec4e412da12c4e1a487ef812c7ffc3be2cfc540128290c3cfee5850fbf600963ffed7c5068b824dc17de175f066fab7139f8b1fff06bf827fdcb0a0cfeebe2c314c3ffecbc5062987ffc2da609570f3b8267d5b8a0afef5e2c314c3ffecbc5fee28374c17a60c57043b8327c11fe0bed71d4b9ba54389fdc5f6e2af7161b2e09b7058faa713db8b1ded6afc6b7172b8a0bed62e2a9715abf20d5f5ce265716101e1df74ec2697161992f684e2e2c7c5c2e6e0bdf4ce26e71616fea9c4ece2c5e3db79199c5cbf482fb43beda9c58fff836dd430a167ef8e2c79b5abf1b1c58b92a1b13a38be1c50bfa9baabc38b175760e2687163d9afe84e0e2c2dddb792f6c50bff85ddc3bfeeec58fff85bfc13da8ec5cbf4bae63ed8b1fff0b1f8317c127e0a3f045b82cfda48986c586b9b0424f6766fe34962b2b14167e9a44e562c7b75658a16bd4ec26cb17870ad2c584f6a0e63258b1fff057f87c7c3ebeae490efcb4315080af7450bb5823ac19e609f30b65827ac1836171b0bc994c9c3ffe16133c22967c43dde3ee70b66921fc173696454f22ab914165dd0c58efca1015ee8acf4504f5877ac19e609f30b0d87e4c2f265643299373d16a64edf615da27dd163ffe16d53425878ec17360a2706919366cc8960b2edda2c7ffd468a0d1b06798306c424a2e7f0f778fb9c90fe0b9b4b22979e3468b08010fffb191418360a1b067985bcc1316082b0f65bb9250a8a08a50f7787ec42c264cbb3222939030a8b1fff50a282e6c10f60a27243f9366c3dde0d39322587ec42c260b99244382cbb428b1fff4b2282cbc794216cd5722a79163ffeb36153226b9161536085b0b4d8316c2c4e4d9b185c659163ffebbe15322d888c197dc645842987e4c2f262b871ace769162caecf84cd22d812c18be093f051f8213c112e0af96922e0e65f88a16cd0fe6820fd6412ed84fe22c79b5d88a089f30258307bd88b0af93ef587cdc18be0a1f0427878fc112e9f850ef885ba51c5217250efc9298c58020ba70fd38319c2d360b9b062d8336c1b360d3b1772923ece066162f1550bb614107d9f85c714835cd9261af858fcfa38a39f0b0c010fff825041a821f97052b8355d570a1e6d5dc285fd4c095bb8584f68325bb70b1f576084bfbe4192dab85c5c2a9a14192d8b85e08487d5be70b83850f8b85cdc2dbe0bdf51c2c317d870b09ed4bf460e17db0a09b7043b87cdd3b0b09ed6afc7b617450a59fd42c287d2414ee08b752c28335dcb0b0bed6afc69617abf2f2850bbb61617130a0c97049f82cfc147e173f75ccbca1592618985d942a5a159d0a818504bf82dfd430b080f05f6bae63030b09ed7f42e8015abf2160f0574820b507f2aff8e742c33242caef68585ab82b9c17da99f8cb42fca15b90ac684d342c2d5d33f1c6858629a8015950aeb9906e985ba507f21df9484272a1618a61ed35cfc7ca163cdac884d942c7d5c2efe1f9f0b74b64a3450b0d730bbb87d5c2e7e09ed764277216199216576afc7b217400aa8057374732163ffe174f0faf85bfc1ae6c1095724967f5310a17257a02879b4eb0a5326cc42c7ffc181e1ded7a02722162e4af084c442c2e6da221f0858bc9833b4b3e2227ec842c7b7418a6f4055e028250c16860dd305e9bf014127e082d57fc8db45a35217255502859e4a302c1050faa9888db9b2f6593c66827ac2bd60beb067985bcc2be60d4b06658272c19360b2b0b9cbd41413de54fd0fbd823ec2d36099b066d87a6c8301f5058f4485b74728e788305fcbc4143d920b1d05248f4cd82c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e70b6b82edc10ee1e774e6a724d63ffede3504c782fbc2fde0b1f0b8f8327d7c6a0c1f608485e7b7c6b17f54ec2778d79faa8e350f7385e3c139ec154c71ac7ffd4c6a17170fcb827b5170a0c96d31ac7ffd346a0b370bdb827b5d82a08b6cd1af28d412fe0af963ca728d63ffe92350faf85b7c17be9cd4c91ac7ffd7faafc3505d1a735419fdfc358fffa90d43efe0aff0baf87ffde2aa163f0fff85bfc1ae60af90fffb3793486ba6d57c1a8255d39a9f835ec1a82e7d39a9d835d81aaa0d42feac034d41ac2be5372a090f448a85ffb606b0bed601a878fc167e0af9444a700d7821217ff4b14a6e537fab1fff066f823fda02a09ed049f73f563dbaecd555ea832f4157a0a430b2b829dc19be09ff64ea8583da02a093f057cb5f1357ab1fff51ea82e5c1b6e0d4f06af82d7de6aa167ed1eac7ffd8baa15e704eb8363c2f1e174f04e7bbe5593aa08f9067c823dc2e1e16e90f52b16854c91c5d58600b67542e820b3773ca767563ffe89d50baf87d7de809c9d58ef8afd5313ab0c010b74afb541a82171706abbfb55170ae585064b7fb5711aa0ae6df6ac30043dba1df94b6a87f542c6a1e35040f82f7df80a9be8cb6ae5e558daaa6d584efa73538dabbad5050fb04254bd1bad5c56a830943d4a9cd505d1b3d54121d8ad58f6e8314d39aa0ba306318298c2cc61eff0b1e82cf480fe88d504876735615f29b94f66ac20043ffe0a810f7087d9c3dce1617058b8365c2f2e0c5704aba6e5411f20cf90ef3a5e54112efa494324623563ffebf550b8b82cdc2f1e0d5f0baf8337c13be0af948ca6fd56180281550612b05555f2acf55860087ffdb6aa0d41066487e5c2cae0b576dc287d5c105ac109064b76d563ffe17d969aa82d7c2cfe097f79aac2dfd87d2fe54e9aac30043dba1fff66aa858d43c6a081f0faf85b7c17bec6890bfaa6fa39aabf4057caa82a7c2d3e0b9f0fcfa3a5582120cf943748287bf2abb1550521877fc1ae6c10969d487b3415f283f8f8aac5fd55c91b155fe02b57e43c7e0b3f057cbca5382ab0af977ca6055615f2be54ff2afb014147dbe55f7caad9551caa0a43052b831dddd298e55e48a87c0daca9b65584bfb1e53acab0c01532a85d051f29a6558f6e8314c3ffee855065e8250c16860bd30b2b823fdcdd21dff608485c94127ebc6904f7bb154105af7950efcbd1544f622780f62ac375417aa082d7c2abd1561802a8c90b6d82e6c10f60d87069c9783c4c01f8558f4d8266c11f654fd27217a1563ffe90550fcb85bfc1ae6c1090b92b119320ab8c050600835cd8212172505c1aae94192e0d4153427be56199edbc8d7cac5d043e928f95853bb9e53ef2b0c0104eab9f258dd197958bfab57e3cf2bec156afc822db8f2b1fff05cb836dc2cfe0b7f4dcaf8e541b2e09b704a78357c16be1e7f06bfbb01528c9e3958400a36543d020ad705c785b3d11121f8f72c287ddd122a0bcec6cac5b75f32a083d06efb16541a7ec10905ff716562fea257f7af47e65610029195044082a04162ed195044b85d5c1ae6bc6575727465782121756c8cac5b751d2a17dd0fdb82b7ddd2a0a0f674ab96143c7dee95e74aa24542bfdce95e084857fb1d2bf295051b87fbc103ec9154d4a877c5152a1f9f06b982e0c2e4aada4cd4ac27dd152a0a1f05f6a8013152bc1090fcf7ca57b92a17f55e4aa0a543faa9d1506c185f7b052bc1090fefbd8a3792b9a4905bb7725610021e89444a85a043ea208d1069b8780416021f37648aa1255cb0a08d6c24ac5f65d12a0cf30bb58c9fc16ede89585058322de38a93a4c44ae42543faa1fdf06b9ba993212bc3150f81b8c5410be8399478a877c42fb2af1506b9abe135e2baf850b92b8e931e2b0bf7057485cfc9e7a0d7305c187a942ed608eb0679827cc2d96171b0efca742458020d5d05d38b0542d3630b90b1778c57a58aed256afc70c57922a085f0bef835cd682aadc4ce8ac217c2fbe0d73788aad0543c4a0d250612857dc3ede09af0574ba4541baa2c010fd382e6d3141e9158efc827350121c915d88aa4453122b0d735e327c4561ae6ab64d88ac332413ceda44c88ae98541ae617774f0a82f3cfbd61e6d72f4997e33c2b1fff0b7f82f3c2eae1dff05bba585413daf6c4cb0afb21417be8ec4d30ac7ffda42a1751069b826dc176e0877590a87cdc105ae585223ab8793642bc10905bb7485618021fff6a0a85d043e921f670f6b85edc14eeac15760af04242eedac15845bb961419ae17775a0ac5c9556c9d4158f6e8314c3ffe9015045e832f41ba608cf047fb4054127e082d70f2877fc2e4aebc50b077405782121dfec80aeff94129e0b5f7602a099578ca177edff2c7ffdebcae1e50612a9f94171e0b4f444487e3dcb0a1f770b9282f3b4fcbfde555f282c5cd486089772c28339c2e4a1756d5f2f4f95ed8ac1093755879b54bd1d3e58bfaa0f943fbe1f9f0bffa9f8307cbbc6556e27f7963ffe0aff0fafab9242fea65f966f2ef195fb8a0c0efaf2c7ffc2d9a7a2f78f2be7955c9217cd6642832fbf3cb082d0fe6b2794dd561e6d6344af01393cb083f5904bce13e3cb1fff05a7a2224105a1f8ef0f2c7ffd6dcaaae5056b87a3c171e0b4f0467a22243f1ec4e572c2af1943eedb6e5840087ffc11021617058b85e5c18aec4e56084af195f492eae5f2c28339b55cbd2e5069b8207c2dbeab65627274b963ffebce50f36b4715d6caab6504f682edb79cbcce5043b82ddd8212d5f975b27339756ca1dff7fb282ddd49ca1ee90f73b671349cb1f9f6272c7ffd1eca16e90fefa23943d9e09df68e2879b4885d88e58bab85f7dc1ca0bcf7e22b6be3c1cb17f505e7a3b143cdad1c4ffb2c5b34f45e0b7757b287ba5b389af65d3b287ffd1ecb0b4f0baf87d7d5c92d1c50bfabc7134ecb082d05e7aed942fbed1c4ddb2c79b42fbec68956027ad973492ab65840085b743ffee1650fea820d4146a0b370ff78357c2ebe0cdf04ef85ba522ca17f54ab285b35ba2215f731fd87a94dfb99565e8b2879b42eda40d50afbbeb447a76) (ReplayFast.packedGroup 1 0x10021fff729a87a043dd20b8f04a782d3c119e88896c32794d63d121fff649a85d441092))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 111, 113, 136, 145, 155, 169, 193, 206, 213, 248] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h84, h90, h111, h113, h136, h145, h155, h169, h193, h206, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b55 b56 b68 b72 b77 b84 b96 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
