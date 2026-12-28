import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(54,true,true),(11,true,true),(11,false,false),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(54,true,false),(11,true,true),(11,false,false),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 745539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210971) (leaf 4210947)))) (.fork (.fork (leaf 26) (leaf 2)) (.fork (leaf 11543470124) (.fork (leaf 11543207980) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4276483)) (.fork (leaf 1925211) (.fork (leaf 1925187) (leaf 1925179)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 128108474212521) (leaf 128108608643239))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552961672) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4497955)) (.fork (leaf 4432411) (.fork (leaf 4489617) (leaf 4424081)))) (.fork (.fork (leaf 226) (leaf 4489627)) (.fork (leaf 4473219) (.fork (leaf 1015176725534081272640691126410) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112709673787525)) (.fork (leaf 113810124972175) (.fork (leaf 113809185431687) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 154) (leaf 130))) (.fork (leaf 136904835899561) (.fork (leaf 4555235) (leaf 4424105))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4538755)) (.fork (leaf 4407683) (.fork (leaf 136904835915945) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 125907840344261) (leaf 114912724066449)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 62129722466349) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 4473289) (.fork (leaf 137826103698209809360273544) (leaf 87420906365063)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 128108474425509) (leaf 13422362683))) (.fork (leaf 13422518344) (.fork (leaf 8255332411) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 99135754527527676485877768)) (.fork (leaf 53332287332425) (.fork (leaf 61029808365639) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 59930162520133) (leaf 98))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 67626341195803) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 66528037642343)) (.fork (leaf 13825065019) (.fork (leaf 62129856700463) (leaf 11677425710)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129856897103) (leaf 55531042054213))) (.fork (leaf 13690830907) (.fork (leaf 62128917192783) (leaf 1712209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 62129856897071)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 90671650296583557193433100) (leaf 37934023614467)))) (.fork (.fork (leaf 55530236715013) (leaf 42336097181701)) (.fork (leaf 37935634227203) (.fork (leaf 4342019) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4227401)) (.fork (leaf 4227373) (.fork (leaf 4366867) (leaf 4235779)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4211043) (leaf 128108608430249))) (.fork (leaf 127004935774343) (.fork (leaf 62126769446957) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 4407707)) (.fork (leaf 4210999) (.fork (leaf 4506027) (leaf 4530727)))) (.fork (.fork (leaf 4522395) (leaf 128759233702949702855835786)) (.fork (leaf 8246941245443) (.fork (leaf 39033669476355) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 64328745918563)) (.fork (leaf 4260209) (.fork (leaf 4268551) (leaf 4243757)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 93694038668630720082395158) (leaf 35737953558581))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 12214296630) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 12645390409731) (leaf 62129856946281)))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 11545744547843)) (.fork (leaf 4243765) (.fork (leaf 39033266823171) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 4276553) (leaf 55531981545509)) (.fork (leaf 4292977) (.fork (leaf 62129722662957) (leaf 469803011)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 95119098552453) (leaf 106390194929469984315408416))) (.fork (leaf 53332555767885) (.fork (leaf 129361999467265690067828876) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4465183)) (.fork (leaf 4456849) (.fork (leaf 4243811) (leaf 4260143)))) (.fork (.fork (leaf 4210991) (.fork (leaf 1171471) (leaf 120899075936032527735685256))) (.fork (leaf 4260111) (.fork (leaf 125906229469349) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 1155085) (leaf 1252872095844639916863203786938)) (.fork (leaf 141304358969537) (.fork (leaf 4260191) (leaf 4473315)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 250) (leaf 4243725))) (.fork (leaf 4260161) (.fork (leaf 4227393) (leaf 1109271653573455062324326301856))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 95118293082253)) (.fork (leaf 4489665) (.fork (leaf 4407803) (leaf 4407723)))) (.fork (.fork (leaf 4456873) (leaf 106115557138605)) (.fork (leaf 35737953542169) (.fork (leaf 35737953558553) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4325697) (leaf 4292929)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 39035280089091) (leaf 88859811120682653817520134))) (.fork (leaf 4260135) (.fork (leaf 1876069) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 792320313167227029817276104736)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 106390194929471083827036192) (leaf 4227425)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454243913)) (.fork (leaf 53332287234073) (.fork (leaf 53330676293657) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 152334099125939478508273848)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 4489723) (leaf 4424185)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 4260151) (leaf 1892455))) (.fork (leaf 114912858284177) (.fork (leaf 136903762043081) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 137826103662177163849269384)) (.fork (leaf 108312969388163) (.fork (leaf 127008828350631) (leaf 1351717)))) (.fork (.fork (leaf 134705544192165) (leaf 4473337)) (.fork (leaf 125905424130181) (.fork (leaf 15504023779) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 135801968418983)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 136905641205941) (leaf 4522489)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4506025) (leaf 22541666164741))) (.fork (leaf 22541666164743) (.fork (leaf 89464347826477860678582280) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 102762089264516544363790356)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 141304224768221) (leaf 139101174472885)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 122109330011298504329281668) (leaf 121506572230805))) (.fork (leaf 1843297) (.fork (leaf 4260137) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 140204444672183)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 4424137)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 129363770408741611182047372) (leaf 4292961))) (.fork (leaf 4276601) (.fork (leaf 124527476834463938610626700) (leaf 106115557138589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 17043571204103)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 99740291233317385788735498) (leaf 4243789)))) (.fork (.fork (leaf 4211019) (leaf 4260193)) (.fork (leaf 62129454243881) (.fork (leaf 90068884532267569981440010) (leaf 4210987))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 15772008494)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 29140078370853) (leaf 35738221977645)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 69826572574823) (leaf 68727060930605))) (.fork (leaf 4358523) (.fork (leaf 4276579) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293663)) (.fork (leaf 68725987057741) (.fork (leaf 4292987) (leaf 69826572574767)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 112713432342661)) (.fork (leaf 4440525) (.fork (leaf 4424141) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4440475)) (.fork (leaf 4456911) (.fork (leaf 4407759) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 107598678076773038304034852) (leaf 68727329300565))) (.fork (leaf 55528357437477) (.fork (leaf 1613893) (leaf 62129856946257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 118211393167559)) (.fork (leaf 4243813) (.fork (leaf 4211067) (leaf 4227369)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 4440451) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 110510650499205)) (.fork (leaf 110510650499207) (.fork (leaf 110512261177481) (leaf 1122313)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 90673421238059478307602444) (leaf 68723839311917))) (.fork (leaf 1286173) (.fork (leaf 120900256527653245146988680) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 69823350956079)) (.fork (leaf 35738221912093) (.fork (leaf 1302559) (leaf 68725987057693)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 122609976598687) (leaf 35738356146207))) (.fork (leaf 4362543137) (.fork (leaf 84023517546408279781031942) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 15944596496389)) (.fork (leaf 4325657) (.fork (leaf 4210967) (leaf 4309289)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 62129856913489) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 4362575905) (leaf 84628054252200188107194376)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 53332287332377)) (.fork (leaf 4424109) (.fork (leaf 120900256599719085723467916) (leaf 106114751766673)))) (.fork (.fork (leaf 15771992108) (leaf 15772221512)) (.fork (leaf 15772254284) (.fork (leaf 15772270670) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 129363770354696766184784012)) (.fork (leaf 1810525) (.fork (leaf 139035177109791426989342860) (leaf 56627600613383)))) (.fork (.fork (leaf 4424101) (.fork (leaf 24740957921293) (leaf 24740152582149))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 82209907429036952849072136) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 69825498701855)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 59930162520101)))) (.fork (.fork (leaf 61029808365607) (leaf 85837127663781805736230924)) (.fork (leaf 15944059559941) (.fork (leaf 92487031319406406267060242) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 52228882915351)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 4227353) (leaf 4424157)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 1908841) (leaf 139639713815582235803861190))) (.fork (leaf 1826911) (.fork (leaf 1777753) (leaf 136902151184553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 4276505)) (.fork (leaf 30238650343447) (.fork (leaf 106115288719529) (leaf 1515577)))) (.fork (.fork (leaf 15772057652) (leaf 136904835670185)) (.fork (leaf 17044108140551) (.fork (leaf 46731190542357) (leaf 4440541))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 13745036271623)) (.fork (leaf 13745036271621) (.fork (leaf 69825498701903) (leaf 68727060930661)))) (.fork (.fork (leaf 4243741) (.fork (leaf 118210990497927) (leaf 69827243663423))) (.fork (leaf 59927477723173) (.fork (leaf 4309265) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4358513)) (.fork (leaf 61029271330831) (.fork (leaf 43432789811215) (leaf 43431850270727)))) (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 64328477483107) (leaf 66528306077785))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 68723839311901) (leaf 4243837))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 99740291233316286277107722)) (.fork (leaf 4211023) (.fork (leaf 68727060930637) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 61029271330891) (leaf 100344827939109294114897932))) (.fork (leaf 4325757) (.fork (leaf 4309325) (leaf 33537051025421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260201) (leaf 4227405)) (.fork (leaf 68727732019293) (.fork (leaf 93696104730989123407757334) (leaf 4362592317)))) (.fork (.fork (leaf 4362575929) (leaf 53332555702301)) (.fork (leaf 13422977096) (.fork (leaf 12953559201) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (leaf 16308863020)) (.fork (leaf 138005287166179) (.fork (leaf 138005152948451) (leaf 140204444672215)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 4407767) (leaf 136905775440087))) (.fork (leaf 66526963769369) (.fork (leaf 13422911560) (leaf 16309092424)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13423304776)) (.fork (leaf 92918464454789) (.fork (leaf 92918464454791) (leaf 13423370312)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 140848787191137255437123730)) (.fork (leaf 4407763) (.fork (leaf 138001260044443) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 16980598971)) (.fork (leaf 4424181) (.fork (leaf 148707174052606756505026764) (leaf 4440557)))) (.fork (.fork (leaf 1974385) (.fork (leaf 139639713815581685712470158) (leaf 131407143526567))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 122712686017380005652349062) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 12644987756547)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 14698143899) (leaf 16846119099)))) (.fork (.fork (leaf 138003407855771) (leaf 138003676356763)) (.fork (leaf 2089087) (.fork (leaf 110621361574202983892762670) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 1275125763)) (.fork (leaf 4362592289) (.fork (leaf 112161863598126) (leaf 11677319187)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 8523833403) (leaf 3959676955))) (.fork (leaf 483347) (.fork (leaf 67623924883483) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67624059232283)) (.fork (leaf 1531963) (.fork (leaf 4292907) (leaf 4260207)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 4309291))) (.fork (leaf 4325755) (.fork (leaf 4243835) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4362477601)) (.fork (leaf 1318945) (.fork (leaf 13422362643) (leaf 13825064979)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 13690953804) (leaf 1531995))) (.fork (leaf 67626072629275) (.fork (leaf 140202699514015) (leaf 1531923))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 1531915)) (.fork (leaf 13690830859) (.fork (leaf 41233498071043) (leaf 105014032031895)))) (.fork (.fork (leaf 122608365592731) (leaf 134804600693310393056346270)) (.fork (leaf 139101174472877) (.fork (leaf 17114833147) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 140244250521373594172883144)) (.fork (leaf 103915460010125) (.fork (leaf 1531939) (leaf 1531971)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 46732801155093) (leaf 4227413))) (.fork (leaf 13691150412) (.fork (leaf 93696104730989123407855654) (leaf 12080537652)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 11677884462)) (.fork (leaf 1532019) (.fork (leaf 67627683438643) (leaf 67627683438675)))) (.fork (.fork (leaf 67627952005219) (leaf 67627817787491)) (.fork (leaf 1695823) (.fork (leaf 13825368142) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 120900256599710839184916616)) (.fork (leaf 4522451) (.fork (leaf 4489675) (leaf 4456895)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4424129) (leaf 4505987))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 118209782210711) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 13690830915)) (.fork (leaf 1794115) (.fork (leaf 113263120072776) (leaf 13825957966)))) (.fork (.fork (leaf 14698528846) (leaf 14698512460)) (.fork (leaf 4456905) (.fork (leaf 127007486189767) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4440571)) (.fork (leaf 4456887) (.fork (leaf 4407735) (leaf 42333143965709)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 15944730714125) (leaf 51129237069837))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 4276563) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 53330676293649)) (.fork (leaf 14698266670) (.fork (leaf 2007157) (leaf 140204444672231)))) (.fork (.fork (leaf 4506057) (.fork (leaf 127008023060679) (leaf 127007083520135))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 42332338626565) (leaf 4210975))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 154147487882384119948886206)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 118208171532423) (leaf 4456863)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4227433) (leaf 4555259))) (.fork (leaf 4538779) (.fork (leaf 40134925950981) (leaf 11677319203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 136905775440055)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 4407783) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 68723839311925) (leaf 68727329169461)) (.fork (leaf 54430859288579) (.fork (leaf 54430456635395) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 4243797)) (.fork (leaf 50033081294923) (.fork (leaf 4555177) (leaf 4538825)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 46734412161093) (leaf 96114251522628260181950494))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 29139809902597) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 113643749955258445950812216)) (.fork (leaf 66524816023577) (.fork (leaf 110512261111943) (leaf 110512261111941)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 30238247673863))) (.fork (leaf 4276585) (.fork (leaf 7718363235) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 942099) (leaf 942091)) (.fork (leaf 7718330403) (.fork (leaf 7718330435) (leaf 35738356211743)))) (.fork (.fork (leaf 745507) (.fork (leaf 483363) (leaf 54429248413699))) (.fork (leaf 54428443107331) (.fork (leaf 6913040483) (leaf 14844279480323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 64327135043605)) (.fork (leaf 13745439023113) (.fork (leaf 68727732084797) (leaf 61028197556239)))) (.fork (.fork (leaf 22541666230281) (leaf 89462576903014139050622984)) (.fork (leaf 57729259970569) (.fork (leaf 40133852274697) (leaf 2039929))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4211027)) (.fork (leaf 4342113) (.fork (leaf 6913024035) (leaf 6778806307)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 286731) (leaf 54428711542787))) (.fork (leaf 54428308889603) (.fork (leaf 548923) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 136902151184565)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 79791760605864921497911300) (leaf 6107144219)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 1946378251) (leaf 6107127827))) (.fork (leaf 3959644179) (.fork (leaf 14844950634499) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 2348965891)) (.fork (leaf 4260121) (.fork (leaf 21442020302851) (leaf 33538661720085)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 4243821) (leaf 4243715))) (.fork (leaf 40134925950983) (.fork (leaf 21441483431939) (leaf 61029271330887))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 46734143692805)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 30238650327047) (leaf 4211015)))) (.fork (.fork (leaf 4243739) (leaf 142057860575698924233867414)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 68727732019261) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 4456897) (leaf 20342374440963)) (.fork (leaf 4260159) (.fork (leaf 4260119) (leaf 4211007)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 88859811120685952352403462) (leaf 34636696870927))) (.fork (leaf 4210983) (.fork (leaf 61027123585063) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727731888189)) (.fork (leaf 16980599019) (.fork (leaf 15772459235) (leaf 138004481728683)))) (.fork (.fork (leaf 138004481728715) (leaf 138004750229731)) (.fork (leaf 138004616012003) (.fork (leaf 137825513366366805143617672) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4522397)) (.fork (leaf 140200686117023) (.fork (leaf 139104127393965) (leaf 4489643)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13825761358) (leaf 1630279))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 139104933028021) (leaf 8523849851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 88520417976457)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 4489645) (leaf 4456953)))) (.fork (.fork (leaf 4473269) (leaf 4424117)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 11275493416) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 51132995510293)) (.fork (leaf 65428391780451) (.fork (leaf 11543928876) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 106114751766697) (leaf 12953575613))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 136905641238745) (leaf 136905775456473)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 1925267)) (.fork (leaf 14698111123) (.fork (leaf 12550627475) (leaf 10403078283)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 98416693764227) (leaf 85222285795459))) (.fork (leaf 85222151577731) (.fork (leaf 13087432835) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 97926681079912863791333380)) (.fork (leaf 37934560485379) (.fork (leaf 68727732084845) (leaf 4243781)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 113643749955258445950943320) (leaf 61029942616163))) (.fork (leaf 57731139264549) (.fork (leaf 59930430972003) (leaf 102762974708232082422267924)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 137826103698205960868233352)) (.fork (leaf 13087604776) (.fork (leaf 13691805772) (leaf 1597587)))) (.fork (.fork (leaf 1597579) (leaf 124807926014083)) (.fork (leaf 124807791796355) (.fork (leaf 122606218076311) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 1220629) (leaf 13422362659)) (.fork (leaf 13422362635) (.fork (leaf 13422714952) (leaf 62129453998121)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 109962437656616) (leaf 69827243532351))) (.fork (leaf 11274772520) (.fork (leaf 54430590853123) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 11274616851)) (.fork (leaf 1925139) (.fork (leaf 1335315) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 11274616867) (leaf 1925155)) (.fork (leaf 1335331) (.fork (leaf 11274616843) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1335307) (leaf 11275231272)) (.fork (leaf 1925235) (.fork (leaf 1335411) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 4292881) (leaf 100067638165556))) (.fork (leaf 33537051025429) (.fork (leaf 12214255651) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 4210959)) (.fork (leaf 51131384569883) (.fork (leaf 11543085091) (leaf 35738221977629)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 4407731)) (.fork (leaf 1499191) (.fork (leaf 106115288703145) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1204259)) (.fork (leaf 1138723) (.fork (leaf 1794083) (leaf 1597475)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260113) (leaf 4227453))) (.fork (leaf 48932092846089) (.fork (leaf 4424073) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 12215148598)) (.fork (leaf 124805778268291) (.fork (leaf 124805644050563) (leaf 1925259)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 15772442819) (leaf 14698217512))) (.fork (leaf 4210995) (.fork (leaf 11275624488) (leaf 2072701))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 4473299)) (.fork (leaf 98967321215016) (.fork (leaf 11275427880) (leaf 100066832859176)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 1990795) (leaf 138005018599603))) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 13087719478))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 9866141827) (leaf 66528037642281)))) (.fork (.fork (leaf 4276489) (leaf 4227337)) (.fork (leaf 69827243729007) (.fork (leaf 37933755179011) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 4243829)) (.fork (leaf 16308830248) (.fork (leaf 8523833459) (leaf 1384489)))) (.fork (.fork (leaf 1794163) (.fork (leaf 12550733864) (leaf 12550848566))) (.fork (leaf 1990843) (.fork (leaf 1925307) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1532051)) (.fork (leaf 1532043) (.fork (leaf 14698332214) (leaf 1990875)))) (.fork (.fork (leaf 1925339) (leaf 1794243)) (.fork (leaf 1794211) (.fork (leaf 1794195) (leaf 1794187))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 139639123456720932223631502)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 59928551661581) (leaf 13825064995)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 140204578889967) (leaf 135805726941411))) (.fork (leaf 4407791) (.fork (leaf 4407703) (leaf 136902151184567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 113039213253971786519593046)) (.fork (leaf 69823350956087) (.fork (leaf 4211063) (leaf 4260105)))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 4407719)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 42334217805837) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 112161460944936)) (.fork (leaf 13690830883) (.fork (leaf 118211393151111) (leaf 4456943)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 11543666732) (leaf 1548349))) (.fork (leaf 4260167) (.fork (leaf 59927477723179) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 40134926082057)) (.fork (leaf 4227389) (.fork (leaf 4292925) (leaf 4424093)))) (.fork (.fork (leaf 1957999) (.fork (leaf 8389615731) (leaf 1597555))) (.fork (leaf 1204339) (.fork (leaf 1138803) (leaf 1990771))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 89464347790445215167578120)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 81000834017446539126980612) (leaf 99517413499013)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 55528894308389) (leaf 16846250171))) (.fork (leaf 99516339626117) (.fork (leaf 4506029) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 1941613)) (.fork (leaf 25839664226311) (.fork (leaf 1417261) (leaf 20341569134595)))) (.fork (.fork (leaf 1646665) (leaf 1187857)) (.fork (leaf 105015642841255) (.fork (leaf 128104447402149) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 12953575585)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 139103053652125) (leaf 62126769446929)))) (.fork (.fork (leaf 4424189) (.fork (leaf 14844413698051) (leaf 4496384003))) (.fork (leaf 4276533) (.fork (leaf 57727112224777) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 62126769446953)) (.fork (leaf 17114816731) (.fork (leaf 138003407790235) (leaf 16309141582)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 30239724216359) (leaf 12080144436))) (.fork (leaf 11543273516) (.fork (leaf 11677491246) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 113261777895476)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 1450033) (leaf 4362543153)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4496580611) (leaf 4456935))) (.fork (leaf 2023543) (.fork (leaf 64327672045589) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 25840603766799)) (.fork (leaf 13825564750) (.fork (leaf 111610833232003) (leaf 85221748859011)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 61026049810471)) (.fork (leaf 98531217821735768226848834) (.fork (leaf 4260215) (leaf 4260103))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 12550832180)) (.fork (leaf 12550766636) (.fork (leaf 138001260109979) (leaf 21441080778755)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 13825630286) (leaf 128154696961127348041973896))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 148707174052606756505026732) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 139034586759936223286427788)) (.fork (leaf 13690830867) (.fork (leaf 11543085075) (leaf 1990675)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 113261241024556) (leaf 112161729380396))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 16308879406) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 85221614641283)) (.fork (leaf 124808194449539) (.fork (leaf 11544059948) (leaf 14698250284)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 124806046703747) (leaf 11543863340))) (.fork (leaf 13087637548) (.fork (leaf 95668786282536) (leaf 11678277678)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 127008023109831)) (.fork (leaf 4424173) (.fork (leaf 4424133) (leaf 4243749)))) (.fork (.fork (leaf 69823350956063) (leaf 66528037642313)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 139104127590605) (leaf 4440549))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 66528305913909)) (.fork (leaf 68727597867093) (.fork (leaf 4243773) (leaf 62129856913457)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 112713566560397) (leaf 12953460897))) (.fork (leaf 11275034664) (.fork (leaf 141303956300009) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 4538829)) (.fork (leaf 4555181) (.fork (leaf 128106595131529) (leaf 105014032031887)))) (.fork (.fork (leaf 12953575601) (leaf 1564735)) (.fork (leaf 12080930868) (.fork (leaf 122109329903209914249134212) (leaf 4424085))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953526433)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 4473237) (leaf 17248559295)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 10939834499) (leaf 1990819))) (.fork (leaf 1925283) (.fork (leaf 1335387) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 15369789635)) (.fork (leaf 4440485) (.fork (leaf 16308928564) (leaf 13087318147)))) (.fork (.fork (leaf 130307497681061) (leaf 13087703092)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 90718904295555) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 112162266251316)) (.fork (leaf 112162400469046) (.fork (leaf 136905775456441) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 13087653934) (leaf 53332690018385))) (.fork (leaf 95669054717996) (.fork (leaf 100067235512366) (leaf 100067101294636)))))) (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 10671595675)) (.fork (leaf 113261375242286) (.fork (leaf 98967589650476) (leaf 98967723868206)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 136904835801273) (leaf 130305886871749))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 4227357) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4506001)) (.fork (leaf 140202699579599) (.fork (leaf 4260169) (leaf 45631544647683)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 2080595979) (leaf 738254851))) (.fork (leaf 13087367299) (.fork (leaf 10939883651) (leaf 2080595987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 11677687854)) (.fork (leaf 745491) (.fork (leaf 745483) (leaf 43435608825863)))) (.fork (.fork (leaf 8389615675) (leaf 1990715)) (.fork (leaf 1597499) (.fork (leaf 1794107) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1138747) (leaf 8389615707)) (.fork (leaf 12214255635) (.fork (leaf 1794067) (leaf 1597459)))) (.fork (.fork (leaf 1138707) (.fork (leaf 1204243) (leaf 6107127819))) (.fork (leaf 3959644171) (.fork (leaf 1597451) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1275109379) (leaf 43432789794823)) (.fork (leaf 46734412128261) (.fork (leaf 134705544192197) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 4292989) (leaf 93091568025198314593222676)) (.fork (leaf 4456959) (.fork (leaf 126945623585576176900653188) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 139105067245757)) (.fork (leaf 140203773452495) (.fork (leaf 136905775554777) (leaf 140204578824383)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 4456871) (leaf 4325753))) (.fork (leaf 4309257) (.fork (leaf 12080021515) (leaf 127550160255335989672951942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 11543085067)) (.fork (leaf 12080341044) (.fork (leaf 12214558774) (leaf 13825171534)))) (.fork (.fork (leaf 942171) (leaf 4362592305)) (.fork (leaf 6107389979) (.fork (leaf 135804116066455) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 54431396159491)) (.fork (leaf 286739) (.fork (leaf 12953559217) (leaf 4292911)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4292893) (leaf 4292879))) (.fork (leaf 20341837570051) (.fork (leaf 4292927) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4292877) (leaf 1237015)) (.fork (leaf 4276565) (.fork (leaf 4496351235) (leaf 4496334851)))) (.fork (.fork (leaf 548883) (.fork (leaf 4292959) (leaf 62129722695761))) (.fork (leaf 23641312026627) (.fork (leaf 2348900355) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 1946378259)) (.fork (leaf 29138736029701) (.fork (leaf 4276535) (leaf 4362575921)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 11678081070) (leaf 1335443))) (.fork (leaf 1335435) (.fork (leaf 16846315739) (leaf 134702322573477))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 15504007363)) (.fork (leaf 13087334531) (.fork (leaf 1990851) (leaf 1925315)))) (.fork (.fork (leaf 1597507) (leaf 139105067245789)) (.fork (leaf 139105067245805) (.fork (leaf 1990747) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1204315)) (.fork (leaf 1204291) (.fork (leaf 1204235) (leaf 1138779)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1138699) (leaf 1794059))) (.fork (leaf 1794139) (.fork (leaf 1597531) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 13691412556)) (.fork (leaf 738238467) (.fork (leaf 9866109059) (leaf 9866092675)))) (.fork (.fork (leaf 128106595147973) (leaf 16980599003)) (.fork (leaf 138003542139035) (.fork (leaf 127007486173319) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 4292975) (leaf 35737953542185)) (.fork (leaf 33538661834773) (.fork (leaf 139105067180253) (leaf 131405532717199)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 942147) (leaf 1679437))) (.fork (leaf 14698315828) (.fork (leaf 37984780302) (leaf 42149421623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 5309055)) (.fork (leaf 5390985) (.fork (leaf 5046837) (leaf 5472915)))) (.fork (.fork (leaf 37850546188) (leaf 45639508545)) (.fork (leaf 38656098346) (.fork (leaf 5653161) (leaf 5735091))))) (.fork (.fork (.fork (leaf 5817021) (leaf 48458424905)) (.fork (leaf 5997267) (.fork (leaf 6079197) (leaf 39193231434)))) (.fork (.fork (leaf 50606170703) (.fork (leaf 6259443) (leaf 4292939))) (.fork (leaf 6341373) (.fork (leaf 6349397) (leaf 39998783592)))))) (.fork (.fork (.fork (.fork (leaf 39595999320) (leaf 140204578824415)) (.fork (leaf 128106595147913) (.fork (leaf 14698111115) (leaf 94018647187587)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 4440565) (leaf 113813078204559))) (.fork (leaf 12550643867) (.fork (leaf 111225898279995991730552880) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 56631493189671)) (.fork (leaf 56628003266567) (.fork (leaf 57731273482279) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 24741897609229) (leaf 33538124898341))) (.fork (leaf 44834103871) (.fork (leaf 5374599) (leaf 5292669)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5210739) (leaf 5128809)) (.fork (leaf 41478251061) (.fork (leaf 5046879) (leaf 4964915)))) (.fork (.fork (leaf 37716295688) (leaf 110514274869385)) (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 5145195))))) (.fork (.fork (.fork (leaf 44968337983) (leaf 38521847846)) (.fork (leaf 5571231) (.fork (leaf 6161127) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 53290852951))) (.fork (leaf 6513241) (.fork (leaf 40133034092) (leaf 40267268206)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 57727112241161)) (.fork (leaf 44297167421) (.fork (leaf 5489301) (leaf 38387613732)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 111225898279995991998988336) (leaf 43433863667727))) (.fork (leaf 57731273482311) (.fork (leaf 100949364581849158054887438) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 100949364644900102929432590)) (.fork (leaf 65427989127267) (.fork (leaf 40133315338245) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 100344827885064449117683724) (leaf 111225898279995991999184976))) (.fork (leaf 65427854876743) (.fork (leaf 100949364644900102929465358) (leaf 4309323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4325659)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 91277957880799342247591950) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 4407755) (leaf 4211071)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 93091568007182266614972436) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 102762974726248130400518164)) (.fork (leaf 59926403915789) (.fork (leaf 46732801187861) (leaf 69827109511223)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 113039213249465437307715638) (leaf 134702859460787))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 4342041) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 91277957943849737030778894)) (.fork (leaf 98530627489893313900199942) (.fork (leaf 69827109511271) (leaf 138001528610971)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 134702859460773) (leaf 57729259986953))) (.fork (leaf 59927477723149) (.fork (leaf 66528440393833) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 1275158531)) (.fork (leaf 53332690051153) (.fork (leaf 4260223) (leaf 4227445)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 114909770817673) (leaf 141303956283609))) (.fork (leaf 4309319) (.fork (leaf 4292943) (leaf 4325687)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.holeEC 2 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 10 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩, ⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 14 (by decide)), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩, ⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 1 0 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.holeEC 0 (by decide)), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.scPropC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 6 2 (by decide)), (sz.holeEC 6 (by decide))⟩, ⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scIncC 18 4 (by decide))⟩⟩, ⟨(sz.scCapC 19 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ac10060819041ac21b3100f5c73041662033080f3c73041782049080f1c04043ea101df8e98834c4112201db87f0874443a420101059087d4402ce053080ebc068403a701a302b04073e0142093080e5c74841fc101c7806f83f82038701310000406fe3a420da10f188768403770e3106104059e3582063100b3406de1b421c3080d9c724414621d2106d0808c438620c310218406be000208310200406ae02c60b208033c724400ce003080d3c7f441fa101a3808081f42033f01010de84066e3ec20bd080cbc0f441e0101938e208063e09021dd0800bc005c006d018b84208061e00820f81001b4007e3702001f05c04060e3802040080bfc274413c1017b850086b041ba205d10e60810040642017786908388202e7088106c88026a02df02810420805bc00820f810180405be17c2044103408051c0902088104e8876441b2209e100e88264202d700a307404059e3da21cc0808dc046c1da100fb85c082f840da21ad1074082b4405a200110e68833443fc1002785908730202af1d210f104021e09a208d08035c290400f700d10ec0403de14020e91044883f843a221d210080870043ea20f51009fc1d4436a2040080afc6e040502009f00af804fc0c220061007b8004c1e02007b0fc08084416a2048104708728408820081060880d443aa203010035838443d020fa1004d835443b82055100438254402a21e50807bc03dc1dc204810e408055a027f02810728804fa01ef0441009f86e040ca20ee10f40801843e221ba107d04057e0502015f007b8009c38a200fb0e40832040902088100408304414a20301004d809441f22099080b1c7484392100fb803d801ac02160e0107488030c11220e4103f081f041b420a410ed08760403c20c208013c004c004e007b007d829040f220e9103e08170411220fe106888019e3a42051105908244400dd015f87888057c00260f010fc0812040882006680afc6e0405021c5100af872041902048104408110401020541018081c8418a21e8105b0811441c02085106b087f040185015f8dc080a0400f601570390801443b8200870fc887a04088206810240822043b220d91004d8056e1f2205908053c029c1fc10157814080c041f02004104208019e00ce00fa8035c01ac0702006783c88019a01ef0a010d6086e443f421cc10ee083e8419c20da1037087384172200f680a9c3b843dc2014f818081c843d01014b8688819040a220910807dc6e0407021d8101c887a043e4200fb07004051e088206810240822043b220d9100a1c026c0b21013f8dc080a041c22061107d0801843e221fa10180802041f020481002087e0410820f010f7087a0201ef0dc103d082e8418c21ea08059c026c1321013b8f40806441d0101338d6086d043d220e9103488027c3b820133054880a4439820b210670874841b421c9106f0832441b8204908099c6e04050201330448838440c220fa10030804ec1c0201270430802443e221fa10013802cc3d020f110f9080c0401ee0086809dc280435820137006b87484124208210e60802cc19c20da1038886c4402220b1104604035e01ae1ac0809bc35840c8200c30f1080c443a4200e68099c280435820fe10e88834443a4201010288870041642016104888190410421cc1056080b04025f01110095c78440801012785c0838440c220fa1003082184142207010fc0808443e02048104708220411421c1106088038408220aa1004d83d843fc20811000883a020247009b0ff04047e35820fe103f0874841b420b210df0876843982026106b080d8201370be101f08026a002f00170ef04045e022e0de0804dc178413c100fb80f08260401f6009a808dc36843b41011786d08338200c71ee107708041a01671ac104108370439820a010590833843a420da1049081b8439c200b28043c6b843b020ae103d080b8439c21d2106d08788419c2064100438018a02270b810e4081384090208e10450803841d021f6107b04043e0ec21b608085c6e0405020b6102308041e3d0201038180803fe1082004107c0403ee0f8205a10720836843b420360807bc720401e704810040403be3ac202608075c32043b0100e7850086b0438020b2102008208401c71cc106b0819040186056104b08040402c21e61073080b0201bf1d2105904036e1b420660806bc2c84010500d3861080e841c8202608067c298404c100cb850080a0401420dc103d087a8438c20c6101d08380408c208610180801843f4200cb07d0402ce016607a08065c6e84174100c7824087e02018703a10320802fe3b4200bb86d081682016f09a100d0402ce3d420ea1035082302015f0e810055c2a8405421ca106504029e3a4204a08051c12041141009f80508770200df006f0d604026e3e420981070081f041e420032804bc37043b810093839080c02011f0281058086c840601008b850082c8406421d21069081484124201210f108388405820641020081884144202210e1083084084100878d60800840f821dc101e08020e10421cc0803fc00840045007b8fe083f043c8205c1001181f0200ef1ac10160823043782007386608730200df064105e080f043981006b86c08019e3b82006386e08170200bf1ac104e080704398100578100803043d820ec103604016e35820641002d82b0400ad005b826080b0200af1cc1066081304118100538100803043e820f4100004013e040207410da0800020097028105a080d02007f1d81001f87102008f0b810ec080e0403021d4107404010e07020d41001fc32040077088102a0400de0502094100a080c0200671e41072081902005f0a4101208710200570781062080c02004f0281022082104090200410fc083e041e02078101804008e37020b8101c0876041b020581000fc26040302001b8f4083a040d020017844082a02002702810e408320409020881004087c041e0207010d8082c040601000f8500808043a020d01028081004000209010005c04043c0100078100838040c0200008001c280404021c010600810041002) (ReplayFast.packedGroup 6 0x36300b8804fc3802090107108748402020d210f10832c40642027681b1c0f44044e0363070440d9e16921e808193c724400621d21028882c8418e20911019340d8e3702020105c08202406a61c910518800c43a420da102888300416420c7101a48244403de035f85c480d6c00020cf107408007c114204810e4087e040702039100c440d6e191204f101abc392415110353810080304053e1b6106488122402620d4901a7c000406621f310177c34840e61013f809f8280205870a01074880b0c05de034b840480cac07a203228005c002c1e6103478410872c406871cc10ea480cc2067f1f3106a4834840e620330819dc080401820c01063880a4e052600008177c28041012032b019b87604043e1f71020086d4405de0170819bc0b6c04560d09045080cce09020eb08051c028c0455032f850081524129204008195c080401821c0104808748402021c910f00832c4053e1b61064880a5e052e00008193c017c03dd0323809f805c2063f0101065880cc2063704890167c0524066102c38dc080804170206d1016180ac41a120ab1028480b3c062f02730e48874841802000103b880b443b121e49024082384088208a1027087a041d0202db0ea083dc206270001017fc39243fe102cf81678082405fe02730e4886f443a4201010e0082124381203030185c05c40616030f8500820243fe205890004819240801030b85248184404920861048483c04060f00e104708084205c70d410171876c206071e71015140bfe389202fb00b8809cc05471c910e9082c8402ce02a2817dc31240712027304048112437a20589017bc0404109102cf816780124044e0e09009881b0405e7027b0109c7e2402e102cf816780bbc02e2027b0db083e2405d60b89010940bbe07a20227014340bae0d82078900988382405cf08710dc48350405c7018f06d840b3e059e02df85c480b6c05be1e7100b840b7e07a21d81016b83844071102db836887ac4045602d10450812043b1102d786408087c11021f110169c7c04031102cf8f38805c407a202270704804c40d8202bf8e48800c43a4205110590831c4122201ee8161c3ac40d62048104708228409c2022b0ec08702407a209310104805c404f602c301658748416420167015f40b2e1b121e71015d40b0e040202c30163c059c1e6201010f0080a7c000102c38107878843a4202bf8f3880a0a05770201040480ade0b120989064840ace37020f0100c487b843e221e808157c22443d120e888155c00040d1204008153c3224151102a38d6086f4400620101028887d4412220f5103388190405121c890e6040a7e1012029b864486d82052f04890149c22240661028f8044806ba05170a01010082c841e6203210e90804041a421f090f0083884035f0f09038486c24161201ae811fc6e041ae2057104b8805c43d020e910220839c4090208e10184810241d6205b101358082404f6023f0143c38241b8209308109c084c05070a010d608700416420c7100f7809fe0ac201010fa8819c41ea203f103d8810043a121cc0813dc724400621d21028882c8418e20911013bc059c03dd023f811f801c404e70d090284809be10121b608135c03443812090905e882844021102478dc082e043f820fc10f2087a443c120e090304828240436022b0123808ce041200d10e048089c0ae20971010f87a041812044102c0812041d02040900cd4091e048e1d7106b8805c41d221e7105f8808cc045f03f10338877c40a2205f10041c202400121ff08123c28043582022701e8824c402e2024707f881bc403f60c010f008748402021c71029083cc402ce00830121c0fc40a620671053881fc439820d6105b84091e37020247010f879c417e202430df880fc43d02044107388120411c20eb102d8808bc04cf0f71017882bc4003d022f81178098e36a206708117c71c41da21d2106d082c8418e2047101174091e17021f7106c080ec43b620db10240872041ee201810740833c43ce20bf101008091c04bf03f10da8819c438e21f510ef8874840202051106f8830043a2205f10000813c413e2089100f887bc41de1021b8dc08228413620a8102408238411020eb102d881a040436025b8f408360407621db08041c6b04116200b10378807ec001e0c010f00809c43a4201010e3883cc40a6207b100414090e14020b810060879c404860247010f8093c0b020e8103b881d440802000f0e008240435e21d21008083f8419620257844886dc404a71cb101984093e37020f7104c08007c3d020e710470816c415e202f08125c73c406610247850080804170200c10fb883604076204010ed88700412020db10e90804040902052107f08780419621c8107b88078403020e8106788000409e20891047880cc4366201f3807880d8204870a010dc082e04358200c1011b810043ee20271010f83d4438e20ed10e908368416420c710df08768408e202430f40826041ee20581074087ec403e61cb103b8873040662026103d886dc416e102438220839c4090208e10758816c4045e023f8438876c2045f1ac1006080dc4045d0237811b86b0204671b810eb8835c40ae2097100b887a043ce2044107388120411c20eb102d8824c414021ac10119808ee080202378e00838843a420d210e3880c840ce20f5103d8829c4398102338d608030404e20f510e3883b443a420da10590831c408e208710ed8801c4045f02b10fd8807cc39620fb10e6080cc40f621bb105d8408ae04560b808113c2e04044e0d8101d8876c41b6205b1024082384390209b10011808ae03621eb107404089e37020b81010f8008c03621eb1000f83a0411420a810240822041d62068101588088e15621e80810fc6e04390204e1024082384088206b10f408086e1562098101584085e16c20f008109c748412621e210107c19041ac21b310105c6b04018208210e588081e39820203819883cc402020cb080ffc12c436c101fb8100822c40162000080fbc30043c021f310e90804041a421e21079881cc403dd01f38410824c203df)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9102cc83e041e0201890e288042c10c20461004886ea43f421b9100288314408ee047b0065c7f043c82099901c0803440332022a823dc2e0408f6048700658120e3a3204830f4c4121e17020499074c8120e0136022b0d7080344102205190f0c83a043fc2021905d4411ee358200c1034c811ec08ff0a99014c8726419320499044c802643e32022b0f7886e8435c20f190068812840e321d210d8c81d8416320318823dc0ea40da200cb0239c746404561ae101c08034408e5047785c080ea40da20d19004d808ac35c203810068820440a321e19074087f8404320ba90239c3e44123100cb85f08032c085700d10d70804640456042b02a84032e17020be10f0c807fc0196046f870c826a40c3203e1011587f8414320aa90235c0864383207a88233c74841b1104638500808041832041903b083a44083e1b60822bc362408d1015780ab83002019700cb022d837043cd1016380b183242089f0c910db0804c4069d045b804d806a40aa100cb85c082f8408be00cb01e3c2064078e00188065c032c08b6044f022b4117e17020be10ff4877a4078f09e1011580f6c35c20fe9021dc20441d01044f806080e9c089e1d490198810ec0e6203c700fd40e9e01821e210488874840a220c010638800c403f60453822980cc203ff0201006087b041d8207e90df482fa407d2022b020f8078435c1044f822b8032c089e1d690ef4802843b620791032080a441bd1044f8d608113c0bd208b104f4807ec35c20641060080784052203c90e90807fc1052034f0de44113e3582043b02298724414621d2106d0808c403d21c3106188113c01420641014880f24074e01ff80b487ba40f221db0821dc030406620c710774874841b421c910e7483244089e07890050810ec03fe0168822dc2f840cd21cb10f348278203ff0201006080cc418e20ee90374874841b4205110e488738439d21ae9064886d84089e036901a782ba402bf02e903d04032e040200c10274823a401d20f6903b486da416d205c10115876c40f220132822bc0804358200c10e6082c8419c20f310e9083684020205210e4881b8439c20b910e748780419d20cb1022b813a411d200e90fb483da40ed21b6905b487704045600cb00af804ca08af00c101b48115c01920dc10198875a41ad201fb00ff4115e1402044f00508082c08a608b102b4807ec0f4209690f504114e19221b6103c4812c4087601688227c2f843cd20e6903348278208871b8105c082f8414d202690e34831a408861f8101088120411c204410e08803843d021f2105b086b841c52044b855083d82088f04690ff8821a4080104438dc080a041e020189008582d843f420c51002887a041ce208e1003487ea41f5207a8821fc6e0439020c8102408220408821f01010b40f6e050203db021d86ea40311043b8dc080a04018e03db07808062416c20c510f4082ea41ce208e102d840f6e0752021101ed823843b520da88063c0a040216030107808031c010104378e4882f240d8103db8dc087e0404221f01024082384110204410070832043d021f2105b080f6a08670ac90364410be3702028105f080f9c3d020441024087e040b521d9107808062402160861023080144028e01290215c26a40351042780608108e18e20252820fc6b0439220a310e908368416421c310e6080f04086103e785c082f843e420b6107808084407ce08e10f5483aa401c20f6081f3c6e043f021f01024082204088208a1064080f9a07ef0681042082204008203f6820dc1204082f06a9059482aa40551041382188103e036e0a308205c35c4395104078dc0832a41ae204a90454802a43e520f290f408100e08820681042081204110200410ec880fde1b220f8101fb40ffe00be072901fdc2c8402c61b6081fbc0a0417c20147004d86ca43a52099101f9c0c0403a209e081f7c0a0417c20b2900408304406520301004d874a408c209e107808074416a2099101f5c72843aa103e78f40808ac3e421ae081f1c6e0405020be10694814a4125201290ec88754409021ca1022082d44042f02170f4040f7e3d020651018040f6e3c520e290d7040f5e1ae2062881e9c0204060103cf8240876420797022b0d7040d3e040200c10258828a4069d03c7869087cc2078708e1007040efe04521c29061440eee08520330811fc28241482023e81cbc03040d82013105e4810c410521c3107e4874841b4205110600831c4005207c901cb80cc2076f020100608300418e20331025881b0402620bc90000877243f920fc90364814440f9103b38d6080304178200c90e3087304066203c9025886f22075f0c0106388000406620131025881b02075702010d608030402620bc90000878043e620101069083cc40e621cc1019880f24074f04b10ee440e8e1b92033081cfc31c419621d21008087c241202032f078440e6e36e203a081cbc08040002024b076480e1c36c10393850080804358200c10e0083004046205c9063881004139203430730807240b420d490098836841782024b0198800043d921cc1076480e3e3a92038b8dd881b22070f1ac10e3081b2435920ac9016440aae140202010e648332405550383806080324099203310e7881b0205e71f090044874841a420c71046480d0e358200c1032082f04019203428143c080436c202c38fa487fc20497020100608300418e2024b0000408fe047e02c300f080a1c00920e9100688089c04120e09017980dfa06d71c010480838843a4201010690878841962032100f740a1e1d22028701b540dfe101203528143c08ac04360286813dc7c241e9203638e908144400620373840480a7c06e5036b81b580dbc06c6028380688082206e703730db040d8e0402018101b180a0c02e2027b01bdc79c402ce029f059083cc43a42010106c48780406ef030f000040dce0912031f819d832420507028300b88060406c502838d60803043ce202830e90871c41fc21e21033883d440c821c89014486cc40e921cc1044883cc43692031e81b7c20240655036b8068806040412) (ReplayFast.packedGroup 6 0x77903dc86de416f20bb901bc875e41af2037f0e48828c437a2003102bc816ec3a420da10080814441a4204b1060087b6412f21be10ed0870c412721ec9042487d440d720f490488805e40002039b0320804c40b561e7901648146c0aee040e8303c38440c0d051b873c819e40b4700590de4416ae01821e71053c809e400b21bc90218871e4101205ab0e14831e40db2047902d1416ae040206c90448821e400f204688305c025c140202010d608182c0b56037f0e48828c437a2058b0033816ec3a420da1008080f2415921ed102588700418021be10e1882124086e00010de4808a436e2051b002c81fc4061d060b8500808043f720c190305809ba09f704fb00604182e3582058b02dd83ee40962041e8303c280404021ac103dc86ee4177203b90000876e408920ba08301c7484000505e38518816ec1b4204b10e188161a0297058300b38052a0b9f1ac10060836e40b720a99014c872643e820f4104dc806e43d720eb902e78178c0bff069102fdc1d8404de0b3902fbc28c40bd6013882f1c178c0be70a2902f7c20241c92029f018c828c40bd70da1049c4179e0bb604008297c14bc3ba105e381378724437a200310e90804040a221c010600821240d72091100298190405921e71009f80c3a0bbf08a107404176e0ba21ab9055c409be0ec2026e82ebc1124057105d38dc0872e419721e8082e7c08040e5204b9045c802e40fa21d2100808300437a20c910db0804c41452000082e5c131c0181051f85f087ce437b2051e82ddc16ec018105c781f883ce40e7105c38dd0816fe3a62089082ddc72443a4204fb8638813ea0b6f07390448400ae0056028082d9c11043d0105af82e8809c43671040f826082ce436c2040f0de4416ae0b56058b01bf406de036e043082d5c0a440b4f006701bf4168e09a2031882bbc080406720577002c4167e3a720041069c406de036e05a082cdc37041131058b8d60872443a420b2102c54165e01821e2102d0874841b420c710f6481b2406610437821b8772438620da105188015c06fd04378060814e4086e037f0e90828c418e20da10f6481b2409f50593810086b0401821b610e48828c400621d2106d08144416420c71049c87b2412220167006482f040a8603c90564810cc02721e3901984163e01be005e82c5c2f0439810587850086b041c7206390ee44160e040200c10474803a41121057f851c808e43871057b81408020418720301056c810e20aef0cc90784405be1072016e82b9c1aa416520aa90194415be007203aa82b5c08440acf08e101a84158e01821f31069081cc409f5055f86e087f620ab700c10e3887d443a4201010638815840c8200c901d14155e37621cc082a9c32441a92044e82a7c3f640801054b809f819c207a702810fc080eac09021b2901e94151e00a203008285c0a0411420a8103ec81204110200410ec88778437b2050a82a1c6b04398202c905908748417b103978fc48101a09ff1f8901fb40e4e1702008101ec87784090208e10440872043bb20a8101d983a041bb205d881cfc276413c1034f86b880762060f0f01018383d820a071b8101d58051c1e02018905b080e443d0103b780408024c090203e10ec88164207571f8100a182d420767022b040886b820a370a01010086b04018200c905e0871840a361c910518800c43a420da102888700418021ed90590831c438621ec907a4824443982033101d9812c41db202ab0eac810cc08020f09000080eac38520869036c4146e358200c1028d8730407920ac901db8748410520503025880d3c06620cc901cf4146e16420f310e90804043c020cb1028d80e4c09fd050b81808026c0a1503b78060831c4076e0331025880e5a0a7f036f029dc04fc054505378dc080a04005e1c4106a080c0415621ad90f40414ce10c21e288297c12041651052b8d9480c020a4f0ad901804148e07d602d8828dc146c0401051f84f08026c39b20590828dc332407060000828bc336413210513814882a443981050f86e08136201270be1004087784090208810ec88364405a7009b04f0874a40b21043f86408141c087e0881039080b4a042f0281045082a04042e0481044087e043bc20f0100c481184012503cb806880f2a0a171b2902c84141e05021c81064081204110200810f80813cc060105038d60810dc3b920bc101e48730209ff00c10360812c409f700c9019840e4e3e120829006c8756417821c6101d54050e09021ca10608875440285006f850080804358208d90784803640fe2006f01c980d0c0c820c71065882f043a4201010e6087d6436320f5904d082b040eb21b5905ac80ebe09a2035881c9c78843a4203928037c08040182006f0033875643c421d21006480eba09ef04c302498134a09e704610780413be01421e588275c35640ab20481047082e6412b20122805bc02dc084104e78f108126c3a42024a8271c238402b103e3824486d82098f0d4901984124e1b821e58826bc134c0b0204c303c88136c3b021eb1026b8124c098e03e306a0800bc1cb200c68249c6e043ba2065902408238408821c11007087a0416c20492826fc030409120252826bc135c170104db85c080344102204d7852c806641d0104d3812c8716402d20c590267c08ac00d504cb852087602098f04c707c883162098f0f910261c7ba4015208a9025fc08ac00fd02178dc08228415020481044087e040d0202168219c6b043a9204330320412ee3a3204590f4c801fc10b104b780608788409361d210258812ce18e203308257c07ec192104ab80a483242091f03c102474129e018200a104f48324402920e690198873a41b420ee88251c1fc400b1049f874487e6209371e210488874840a220c010018807ec36c10497851480cea09270b8105f081e443b020e2907b083aa4154103cf808c808ac0aa203cf04504123e052206408245c3e640f31047b8dc080a04088603e7021787a041f120441073881a043732084102408238411021ca1002087e041732039902d4876443b3205b10fd482a041b32))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7838500808040d120b5902008318409f1077f810080304029202e9024841d8e3a420921046080b0419821bc1038141d0e1402020100d781cac39220a310de8800c43a420da100808144418021be1042483d24000207090784807140eb20a61027c41c3e35820ac104d0804e20ef70be106ac8304402fe079883b9c6e0417021ec5076281b14358a0ac5016287314198a04c50462803140ee61b6103bd81c3c0c221e4503a1828440ec60d44839fc0b04158206408387c7d141e8a0e110308879c4028a1e450722800ac010203d9024082384148a055903a286d140f31077b8308879c43c8a0e4503bd800ac149203d90314823843f52070e83bdc1dec1a8a0a1105a281cfa0ef703730e9087884041e034483bbc18fc1e01051f87c2835440a3d07738d608724400621d21028882c8418e20911032081dcc3a921cc1041080d120ee700c10198872c40689076f8308879c43c8a0e450508829240e7d06bf863881afa0ecf1ac100d1874843c4200b90320806843a8a076b84d081daa0e870f8903a183514057e076683b5c15140e0507678db081d8e3582037302448748412421e21032083e441ac20629038181d7e198208c083a1c70240e7e074283adc2124062507578080821243fe1074387c881d0c0c51075386c4821240e9f1d2103a5c040437a2037283a3c21840c890743838980dcc36c21d2106c4824843fe20945016041cfe05020e110308879c4028a1e450722821840c8a0a4501a880914090208e104408704401020c11010880414388a0c45004d8065c088a1fa1018082a841aa20f6102a882114008a1fe0839dc14bc0f090737806087e140d0d073385308100206270201018780c4a0e5f0e49000041cae040200c10db08324409120c89019d874843e120657078481c9e05d2071a8391c0c040e3f0f85004941c6e02920717833d800020e271c910de88748402020b2100b0801da0e1f1b6106488122419120789019d874840f0a09210dc2823020e17025102a340c6e01821b61018d832420e0f1e2104888126c3a420511024480c7e19120031018f418fe1dc21fa10180406be14020201014580a3c03de0c71065881cc43a420101069087c2412021f3100d740a3e140202010f10823243a420d210e0083004051d06938d60803040c82048f06e481c0c16620cc1019881a4c0c7d07038d60803043982020705908052402c506ff862880c02008703b106c08010a0df703c106e4807aa036f01b7032041bde0b0203808379c0dfc170906ef8590874843e1106eb80008221415d208908373c6b04070a004f0005c002c398106e385f0811040d0204810440810243b0a0d910550827841b0a0bd0836fc161413c106db806080cc408420c710e90804820daf1ca104c240e7e17c20c1100c280e7a0da71e850742408fe05020be1034282a14050a1c85064281214047d06cf8d60871c405120f508365c1a4c0661064b85188192c006106c78db08126c146206410361c368417f204208343c080401820429044281904122204e702888344400620687044841a6e0d36020082a7c153c140106bf81678030203470c7101008030436c20c91035d81a5e066206970125402de358201210f10802e4016e0640834bc2ba4010a069700d1806820d770149006041ade006e0d408359c008401a20c0882d7c71c41ea1014b8d60872243a92067100a58748438e1068f850086b0401820429034781a8e0ef21f05033880cc40d261c708347c03040d1e06a787a8871c43ea21d2100808300418e21bd10198832240402005305748191a0d1f0a01010086b0401820289078281aac0ce21c710768874841b420c010382878c4046205c900f4831c43b420bf9073480cc43d72068f0029876e415d21b05058282c440d4d068f8100828a436b2068f021041aae35821c89035541a9e0392030504e441aae14020201035581abc00020a290fa481a9c084203f10351837e40b5e01f10233874120d470a0102008700437f21d2106d0836241a0a06a28353c048417f21d2106d0837c43a0a05f9035341abe14020c010102878043a420da10080836241a0a05050480816bc0802090503514081e35820207006041aae04020ae9003c820240bc7058902f1832420d4f02010000816bc3e9206a28091c120411c20c1100828048a0d4701f10f0283bc2002f038106a08005c0455069f8500808043df20ef900f841a6e15d20490834bc03043a2205610448838140c81014b8d608030416420c7101988160c02961d110e44804043ea206708349c748418e1068f8610803c41c61068b8698874c40c0906878574832420d070aa90502419fe38e20fe10090878840ce20891032081d240841067b8600808143a420da10e488378409220c90833bc280404021c0102508701405720989060283244080204050de882014020201610002419ce1aa203008337c7fe41181051f828f80c020cd7027102004193e04e2064e8333c3fe4080106638e90870020bef0761059c817dc36c1054f83fc8153a0cbf0da10dfc4196e1b420de102484195e3e1204c907844194e005602168327c171c0801064b86d08144417f209110210819020c8f080906484190e09021c10831fc248439221e6101fc86d820c771df9039c418de1bf204008319c36840bf1062f855082f420c570e9102e74055e02ae01fa8313c748418010623849c80c620c3f05130d604186e167208d082e7c2804040205cf0305827e403f21ef9077c81be435f2061b0114820240ec21ac10db0828c40b1605bb00338368415921ec903644186e0ec20809030bc11a40c271b6102f1c067c1091060b81008182c15f202f90e7c828a40abe05e28307c33e43fe1040f827c87fc41c220ef082bbc12a419521e80828dc712411f200f9021bc7de43f3105e382f186b0406fe058b02dd8019c07920ac90764810da0b571b8104b8815c43d01060b830583de4100205e382f1809ba0c1702010d60803040c161ec103f480ee400ae006705188162c1b4203c90e18877220c170a01010086b040c16) (ReplayFast.packedGroup 6 0x29f05008195c3cca08228435c21ac1a3203868435c6b0410d60d7901c3c0a7c10120656811fc2314047d03838d6086f140c8106578e48800c43a4205110e0083d24065e07828435c6b040182086b040fc2a643932081a8435c6b040182086b0ebc8207c39220a310018874841b42051106388092c3d920911021980cc2103f081f03b280804358200c1032b87184159203830e9087c2417b21b650384820ec36b206c101c38196a070700c101b2831c404960331036081b2409221ec901c18368416ca083a832bc06bc0cae1d2101b282c8418e2024b03608124405e6038300374195e040200c10f84878840e12083b032086d643a9206c1032dc0cc40992065b0774421ae3582086b0e608081c16420ce10190873c43a420da10690872441bc20e21036080cbc0cae04908435c2804358207790dbc8159412ca1d6506b282a9402ca02a507d2803e4124a080907c8829240072040301d58174c05660b45063282c24184205210ed0874841b420c71051880b3a104f0a010d608215c0d4a077903dc86de40aca0965068c82a943e0a01650f32875e41af2082703f7c09e40bdf0a790431c7d4402021bd1014f4209e054a082704048139c10a600c1040f8724414621bd10018815e410461d2106d0804040a220d210eb88741412f201e906388092c3b421ec9035c83d2402f204d1019881f1c1d920c65044882d1410c6064106e2817ba10c70b890e3080b240d920863066c87e941b8200f90d9c8399410c20665078087e040422048104708299406a2026503f74207e04021b61064880b3c36b2024b0774874841b421f0906f08207c01b108678e32813c401f20c6505a281f5a104f080904134214e1cf2082304294209e018208270255815e41a42017904334209e04021fc9023286d84392200310e908144410ca0f4904138036210cf00c10da48224210c71c61073481b2400ca1ef10fd2803641f4a00f900f08312410c20a11078080c1c3f020643832182a8210af029f0e488215c3a421c0101974214e0d220e79042940b3e01821b610648873c4059d085f83948017c0f3e0766842dc030402920490842bc280404021c910de8800c43a42010102888700410920f490384820ec0d120b5902008318403e1082f84178214e04021b61014386d6410920709008082e92109f0201006087fc4050e1f4903d283f041005069f8f3881a7a109708a502018174a108f0e11030886e920e670a0102c487fc418c207328421c20ec0b1202f705d2420fe080605aa8419c3a44101e1d25069281494070a092506f48059c164203210e90834841b120e210419420ee3c120f088419c79c4106608378724820243fe102c3810080e9405850833818781b9a105f1c910018874840a221c0107a481e0a0c270429019d41e0e04020f09038481e0c36b206128415c071410620733027c41eee0f76061e8413c032439621da48411c080439221bd10018874840202051106f8821241e92070905ac8103a103f04c902484206e191205ee81cbc0c0410171fa102224203e101e0da5024c81694101609a48407c203c034a08190f528202c1d49080f840781a941a320aa5040580a92101f080f050480764072e0b24840bc2c841e6203210e90804041a420d890f008388406250803840187292101f1e91014882a440d2208070407832943fd204a5045281efc3892061102bb805cc0149080f84078205c09d21f2507bc874040c3e05770fc482c8402e61d21003083f840c220582840bc280435820297071c83c94000a0813849081d3c02c10297814b8187a101f072503ff80a5e16420f3102578748402021c910f00832c436c20201006080a7c052d080b82bb87e2408050807840081d0400ae01ab030f4200e11221b25024841ffe164a0325030f41b9e3da206310e92834940a4a092506f481b9a0aef05770dc041fde3d2207f70f9441fee0e8a1e250092871443fe2067102f8814443be107f78094876440902044102d541fce0912079283f7c284410c21e2483f5c1624050e0989000041f9e3d0a016b84388350206cf0ab101b34149e0502008106088026c0ce61d510e5080b6438820d4101208149a01270b81014086ca40e420c510fd080aa4140a0e2507d441f5e3702028103eb81c7c013603e106088024c09021f8100b541f5e370202810ec881f5c3aa107e3812880c0202e7068100b98147a0fbf009b03ef41c7e1322071f0339c19cc050107df85f08164413221d2907c2827820fb705910e9480fce365203f2828fc0a04088208410240801043b220f81028f826420ce7059104c886ca40ce507d782408728401020b5100b541bfe005e06ff06a0405ae1e02015300c4400fe37020b81014081894144a02250e12872a4184a0425041280f441482003f0ee88060402d504af859083cc43a4201010e4887804095d07ab8d608324439220a310e908368412f21be10ed0824e409a207ab03eb82804358204f103e98033e0a860fc5056481f1407920025006787f120f571c910518874841b421e31063887b240f560e3083ebc1f3c398207d38de286b020f9f1ac107e281f140741023f811f8182201a70a010d6081de436f20379006941f2e366206c883e3c13c416120c2083e1c2d643fe107bf850080804358209f900fc87be41df21cc1023481eee08ce0b208271c138c1fa107b782408728408820b51015940e6e3662039a83d9c085c087e07af81158008a0f571ac1006087184378a1cb10e6080cc4159204890db881b220f4f0b21079881e8e3a4201010e48832c40635079f8d60803040c8204290ea48371436c21cc10de8815140202079e825bc03043f0a0dc9025b819020f3f07d105e241e6e01820c710198872c43cb103638f1080d8c1221079782108082c078a01ba83c9c6b0401820713064880dcc3a42092101608230437820cc103c7c0524040d078b8db08126c39220a310de8819043a420da10080825e416420c710ee2824e402c204d103c3c2804358200c1003b81c3c39820b310198837241b8a0139018c817141389)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8710ee8874e40902004106d881e541a721b8900c486ea40729036781b38710211e702810ee880b643a7204810e50801041f2a06a905948020418221d51069c82aa40136019700c48024c0fc609908473c21c411cd0887814f80dbc39220a310de8874841b4201010600825e412720215042481344118508e785c080a0417c203a903c8805ac3ba20481045081aa416520795047383a0415520af1015486e54172a03948441c03040e5208830e48815cc3a42024b027382c8418e203ff00a54220e0182072904418221a0a2f0a0101bc879940a2d06f78ee881504090208810450832041d02022b037b4145e053e1bd100808085410920cf9041b417be14021ac1029f81de40f720d1906b282a9402ca03790ebc824940bde1d71014f8724414621bd10e90836840202097901a48771412721f510268814c4382a051700b58765401820809064483924063208d104e28182c11df0d9506e282a2438ca08c6828bc774405b204810e50830443aa208090644839240632009b028b423ae045606b28473c2e0411420db1074082bc40b0205948245c0a0417c20d290294804a211b70581046bc2bc41329073b843881cec02d508d380ca810021127089304698235c11b608df8f38814fa022f0117042d4236e11b608df0054822ee115208ba846fc237c09161e95074a81a54152a02950e4a83254080e087b00b58096411c71ac10404832241c92029f01b18724414621d2106d0825e416420c71049c813440686031905648162a11bf1b81014081254112a00950f8a83c540e2a1b150203821ec02d61c59046f82904005e1c4106a082ac415b20b4900834237e033205cf01bf8718400cd08db8d7282c54091508d7868c83594091508d3824c80c54091508938d60803041f1208a3025c8207c14021ac10449870540a7e089783bc81ee410c7086302984224e140200c1044987e14112e08cf81bc87994113508838fc28225a11471ac100608228c3a2a0f9106928249419120e49014f80dbc06c61c91051886f443a420da100808300412f20b21049c80854109204d1040d8230c11a20611008a8220c118d08a387c8834940d05048b80608122c1a2a1f8504518229c0a7608cb83088231a115f051500b8822ba118f1ac10404832241c92029f0e48828c43a420da104bc824e4122a04d1040d82344022a1e14829dc0a7c39220a310de8874841b4201010e008300412f20939010a8212409a2053b0461c280410120c89072480c4c0c2e08d1070a822fe10d20cf8845dc0054164a01d90e5483ca40c520a090f948101c116508b781eb8101a11670039020180edc0756088a8457c3b94084a0e4506f2820fa1157052700c783502114f0a0103528159412ca1d650552805943cca0fa504928100c007203ab01db816ac111602a50f3880a7c39221bd10e90804041be20849077883924101204688451c280435820729025c8225c0ef207b901bc8799411361c15029881aec113f1f5100cf8324211370867014f4225e040200c102b98324436c2076700e3c6c9408ca005f00e3822420ae700c10e4886f443a420101059081f4400be06150ea2405ae0f22016a843dc77443a72048100208110401020d3904454224e01820729025c8139c10d608870e488748416420c71002f8052a10d70a0101bc8799410ce1b61012587484142a0d890143c33e4050d08678e4886f443a42010106f88085410920ef1067c8162203471c150298871c43ea21d21008086f440345014b83cf80cc210ff00a30ee84221e01820729025c8139c36c2085f0101c73c40405048b8d60803040916081f0d6080304110e087f03528052a10ff1b8101408030410fe0143043383054082a04070404832241c92029f01e8800e439220a3101d580edc3a420da100cb8062412f20c71049c87e8409a20331018080c641dc20a39040a4050e3702014301404219e08060867000a83e94028a05ab072480f440fae1ba50423821aa10cf02810060800e4075603b7043380f5c10120c89072480a7c07a201970e48828c403121d2106d087e8412f20c71049c80c0409a20331077080c6414721e448433c6b040182040704338052a11171b81014080f44032e00db80c487e843e2203de8433c2804358207790ddc8219c07a20e49014f80acc146200f906d0818440cc21f98843fc21fc01b6068304458224c3ce2087b04b2815cc1f4908938ef2839140ae5088b82b2837943ce2088a8341c2c94124a1e7103414036e14021ac10447821ec0ef21bb9007c83924053e1c65006d87e62111f1e71030881792110f1ac1006082a9402970809064483924053e03630e48828c43a420da104bc82c8418e20939026880cc406321bb10441c371407061cc083dbc76440f6e1d5080a1c1894144a1ca90ff28102c104a00390ee88050c05b100db806d828c2093f0c7106588748402020fe503f28127a10ff1d650212879c410f5048b85c080a0417c20d29029486f9417ca00c5024580f9210f7087b043f8220a0d9f00c10198831c419621d210080878841e620167036781904029602068441c1a0c1106088704458223c0a7e1de500b8815ce007205728447c14fc1c89088b829f83792110f053f02124220e0a7e05e48341c14fc1649057385c0815cc025207df03918354412b20d91056c8142c11c20881074087ea413ca0f990341415ce170200c105f087644090208a10608815cc1d0201e504f087b9406620c710e9087244053d087f8772814fe0a7e029e843dc7de410d5057385c0822840ae60f990740421ae0182029f0e48828c43a420da10372831c40cc20e8902bf80cc210e701f10f4482242104f08270e24808a43ce20e110308821cc10d5087780548292435c9048b809487644090208a106ac83a040022048a8439c0e1c10df1cb10fec408fe05020ae5017287394047d07238140835440e45056f8dc080a0419ca04e50472815bc01c9086b843581a94070d086b84358195e0d220e79032b401be02c202c08179c2e0411421f6502ec83a020cb70441024083d920caf) (ReplayFast.packedGroup 6 0x67107a8822440b8e07390200877e41bf201f08327c0804067208090f388193a0c771d710404818ec19e2020105c0879c4027e08d50e00834943a42003706c483f8439221e21004080f643bc21b6106488120411c20881028481e2402620989057480b5439aa05b1054083a6408d208910740808ac0f220871009286d541256059501b883f420c770201009f809e411aa090100808780400020771046f4106e0b02048101794256e10121e7101008256c0672064f0eb8804fc11aa1c010dfc834943a420da107c88724417220c9103c482ba4026205d7074c8026410e2016b001c8106c3ba1064f8500808040ab602b70e908700403d206370080833543a221bd1044883244026209890734816240be205110ef8819c40c9e0f50831bc280410921f510ff8816240ce20f510482818da056f020106c487244056d095b84ad81a3c00a60c010357874841b121c71026a83f843c42067f0ff8819c411220033031d41a3e1402068f04afc0404120208490fa887fc40b120f5104f8818da0d1f02010e8886f440ac21b610320811940d1e089084adc0804027e0279046a8240402021e0104ad4224e104e089284adc000411270771044941abe18021d210e38819c40d5e0f5084abc218c1349070b8780806240e16059084a9c01fc072604bf0e40810fc1e020189024082d541132009102208222c01321ef100a987c643a621ba104488029c1e3101538dc08054c05010943850083984080908638431871241c220611004c87c641012094284a5c3e4402e607d684a1c2e0417c209430678800e41296094f81e8815dc088206810420812041102004105cc8764415020d9107c0808ac1d02009b001587f440aa21fe107c28035413c1094b81e88166c128f0e9904a3824cc1a4a05fb031fc18fc050109478524800ac1a4a039302fd4250e0402081b00008166c0cf5063f81c9812fc032e063f00c4412fe3f021f0102408220411420c81025f4218e10361f890431424ee0402092f0000830043c021d21008087c241b1209010399c1c240e66083a8497c080410860c9102f1800c4038a051107a4820ea1087020104c480ba41085086381e88218c125e1d7106b8834940d2208e3034c808040eb60c91038b808040ab60989049d41d6e39221bd10e908040438020c0103ad424be1012020104978238c0d32093704998156c1a4a093b049fc26240c920c910e4886f443a4201010e0280584080a08c0849dc2804040205e302c480ba41b1205f90424817c43a420da100808144405c21c0500f482fe43a221bd102b087d5411221b6103208230405820e69020280fe41622042107aa81e82126f0201049983494025e01110e0086fe43a420da106c482484392207550db083244080a09890f308251408d1093387c881e4410e2016b043d814fa125f0201000083004040a1d2106d0872441bc20c91047181a6410b508638524800ac1a4a0f81034880104108205770431424ae04020b81067882ba4026209890740822441d3204690daa80e4c024a071907e8800cc10220b548431c218c0bf705fb038c4156e04020ae9003c8178a025f012f05004218e072608e382cd83a620ca70a81044081a043bc20577032940e4e01021de100dbc120411021c810540812fa11bf1ac100608224c1712081f029d41a0e148201a2829dc2e04075206d1029d80764395200a90794818a4141208a9049287ca40d061ee905148237c164a01b701e8800ac18820355004080f643bc20f81024082384110200410e4080e640b621d5505408366410820e810115878640aee0923048c8160415e203930d70406de057e01b681c9c6e0407521f210f4080e4c1aaa058501ca82ea20d070683059280f44005600810ef083e0409020881002087204150208410115815dc00fe08e3062c41a0e3a2a0682829dc28043582053b035281de40f72056504b2834643aca0d6505528059410c6055505148156c124e0a4901524249e3ce2053082adc71c43ea2055b0e908040406ca1bd1042d81b0210c70a4100d180a943ce2086280d1c6e0407a20d710047802043bc20f8102408220400821c81054082104045600478ec08011c0345053b85c080a040a761e71043b8019c11b6092705208292402820941058a8145402e20ee5021280c0401021de107c081204110200410e4082a0410820e810115816ac12460155015f80a7a11b70a4907224019e14920de48493c2e0405020a4900a082504162a051500b883b94084a0301004080f643bc20f81024082384110200410e40816c415020d99042083a04045605ab0f0c82554145209270033879540f220871046d4249e036e0155049181e4406fe1e5480dbc00cc1caa0e410f10806dc3a42023101bf830c212471b810e048760407021f210ea087a02099f0a410742877440a820481044082284190204ce848fc72043b22006b008c8195212371d8100d1c26043d0108838068801ac1c520f60800bc2e04006e00810ef08120411021c8105408005c0b020e80837bc1bdc1701053f8dc080a041a821dd102a080b643a720481044087284008208a1052a8304419021d51069c808ac0136038100c48164407220051012a4224e11261c49050086b040a7e0729044181de40f721f0500d180a1a11071ac100608207c11050287850086b040ef21bb901bc87994054a0e65007c87de438ca1f9903308368438aa05f9051880a1a0a7f05ef029f8244a122f1f8901524244e3f1202a504434243e3f121ae4829fc14fc0a370a010d6081de40f721bb906bc823e43f2a00f907d2871940a360fe50330874841b4204a1062a83b440fc20a31053c8224408aa024b042a86d8400aa0ab88485c7e54192909078fca86c520bdf1ac1040f8030211271ac100608224c1c22081f02f74240e3702028100cb8062411ff046105b08053a0bdf0a010d60817bc1f1208a3044181de40f7203790f3283924053e1bd100808085410921f510ff8833e4382a053082f7c17bc0a2f05170443423ee1ae21ae5058a822ba11ef028101d481e4402d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87107c8805ac0d6e00170ee887ac40902004302d98760214870a010d6081de40f7202a5045a829e214071c710fa8877c43a42010102888300414050a3f8fc480f441ae20932851dc09bc12a908af8457828de11f20a3302f24148e05020be10694814a4396a1f8907c8804a40a46016a84e9c06dc097e0a2704e9428ce0eb60a2f81b982c643a420d890ff8423de17020be10534832d4052a04b5012c86b94121e087707c8835c411ed0a2787c080e4c0082084102bb4286e14360a2702574256e0182055306e48256a1457075b01bf4289e116a0a1b01518288e16420f310e90804041b121e0103f5420be3a6a082e850fc017c3a890a1b845a8059c060505b380c8816ca142f02c1046081714016a040084f5c22d413d50a1382af81012141f03d1031f4060e14021ac1071c83c9400090a0b8d6080a5c058208c10505833043ff201828505c6b04018202c1046083304030601490734807a43a420d890e4881faa03070a010d6083244095e05e30e4887304016a1d2101108060a140f01610faa804040a220a038de8817c413c509ff8100828a416b2043084fdc2a04042e08810ef08023a13ef1d21015b4062e0b56018b041f427be0a9e09ee84f9c1acc01a2058105508006c03361f6104b387cd4021109ef8f48827ae3a4a030284f3c78840ac209110e90804040a220c010424800c413c707eb06484277e025e07ea84edc3cd436a2026100124275e03c20f7084e9c1a0c1cca09cf80c48054c1e0101b78220806dc0d0109cb8e4881d6c3a421c01009f4271e04020fe10e888748402021c01060082124027e037684e1c054c031109bf8600878043a42010106c482404027e1ff084ddc396410a109b78290876843a420da10e00830040bf209aa84d9c000435e2089084d7c04040e6909ab809f80c4a134f1c81021f812040102002a8045c1fc40eb106ef85008080435821b350fdc82cd4398206ef006c424ee35820801002b806ac3981082f8417824ea026f0691014b4039e09860c588099c04fc0c6d00ff8047803fc0ba507338fe0879043d2207c100d186d0213470a49001586d04010203d90ef083e043d220691024082384110200410fc0829141732033502ac82a041b220841004d8268c00c207330115804ca0e671d3503994268e37020b8105f08268c0e021c510f70821843d020e0107908030c106a0e4103e08039c026e1b45006a8004413c20e8107c2834d40a69013785f087f8439a209e104e8804da01cf0935001c804de026a1e3484d1c6e043e220e350f408770437e200a10410808ac1345066f8e90824840cdd09a38d60804cc1cf209a3050883804026e00e700458730213470be10ff0803540c6a09e107c287892133f00db005b808ac146a01328399c1a441cf2061102c183f843a220d110e90804040a221c01042483d240e6500b7811a83a44013e00b68365c040437a2026e805bc252c00c2061102c1822fe1fc207e10e88874841b4201010e0081984042a0849050082024163202f70fcc811a4065e1c35045f41b5e13420640806dc6e04050208a105408120411021f8103408778401b60f0083cdc2a840d0208810ec24035e05ee006100158020409020409006b81e5e01a205338508814ca01af0e0106b08035c3b810397861a8034408420f1101cb838441f410397814080bdc00c20a110430878a4081200e10240823840102021101cb4022e01161d21021a87c24107502f7830882c640b061ff1017b874420f17018702e980acc0f6e1f8101d58120413a2083904b1802ca02e7017303c541d0e040207a5039c41a1e018203270fc281e7c0d0e049a83c5c18ec0f16048903b1814240ec2036303a180cac0c82083503cb872443a420f9103cd41e5e1402020105c08324406e6037f018d874841dd206e9039887d641b1200350290804841b42051106908378435d21f31042d80c4c19e209890e24808a40ee60611027c8049400120401013081e5c3ee20d6107c8822a439521f29050483ca401520b2500ec87ba43faa0355000f80f440ca60a110430878a41d02022b07ea81b5c1fa1017387c8805ca0ec71ac10389832440ec6033a8193c03040ece0327005b815cc0d9507eb83f5808020607080901814266e0faa1e8081a3c6b04068e00c084cbc35640ab20481047087644125509938470813820d6f1c810640812041102008102a081ada002f06f7000b83502131f0d2902948195200371b81000d82e02131708a104c3812043e421c810ec04261e370208a105408120411021c81034080e041b021e80811fc6f54047d09838520825fe12f6006b011582284150204810440877440d021de1029b425ee39020c810240822040882008102a0814de006e053684bbc19c412e70f5105ea83ce402f503f381f98164212df1c710e908109a12d71ba503d880fc402f509678e04820441ec10963814082f8401020c11018080f5413c107df845082a040fb204810440801043b221de10dec81f7a125703d904ac81f7e006e07de833fc77543d0108eb820480384090208e104508138411d508df86ea82a220cb71b810f408196c0ba906138d6081084398200df009040c0e14021ac1018181de40f720bb901dc82754059f02cf0309401de002205d8808bc6d1403aa074480b9c015c0e2607408309c030438e21f510e908040437a205610db0832440c26064080c3c2104030e01728337c19bc022e00768327c24e43f89030381818193c0d1f1e7102c183f843a221d210080870040c6d064f8f3880a8c36c20c91006081cdc029206ce8181c0c0c00ad00b3804083044006e00b2831dc32240f15095b836587242059f1c710fa88748402020c710de880b3a0e7f1ac10de8800c40202051100b0824440e7d09578d60803041b7205b90f6a82a6405321c99064c87d041e820ed500dc81b541b4a04990d6a80c540b4a1eb9075c82b541a2a095704ad818ec0c9e1e71035781dc40d1e082703488237a0d5f0a0101008000418021e010357874840202067f06c4871c409aa0fe10f10824040066) (ReplayFast.packedGroup 6 0xaa30410872c40416031b01e482b241dd20cb106d08040417220de1073a83d6410b6069b042a8134413121fc5000482c6408020a1303e182a5a01cf0b15028a8109401cd07678f688082a01cf015507c8809bc06fe09550f2a8008412fd06e781aa802a4141206290e5487ca403b20f290e0480efc10120c91044981b9c01ce0b248373c1b9c3da2063104448081a01cf1f8903298039a077f02810060875c410660f890e588082c06620f110f68831c40e620b250e90834843f12057706c4872443e6204410420832440902004103f587e041f020611070880c043faa001504308202a0367091700d980efc0ece0793047dc23ec155e03550054828240c521ca90f948076411520f290e8a80f443f1206530073875c40aee040307c4805ca01cf043f0073423ee10121ac100608324414be0331063883ba4196206e90e908368402020511026a83f8436321e210e7082e441bc20e7507ac86ba40c820369016a820841b82020b01e082b04134208fb0e8a80f44047e0d7103b9408fe17c20375011f42a3e151e0bd083b9c28040402049103bf81a6c10aa0a9b04498134415460a9f04c481e843f8a009100928002416320401039c875d4142608910e2481dcc03120211047080d4415260b8105f087aa41aea057503a3825d211f702010553825543caa0b15028a805c402aa0ee50212839141bca1ae5052087024053e000102d983e443ae208fb0e2480ada09ef0b89048b806cc077e04f683b3c1ca40972076682d3c289c005504f7855581e4e0d22012f03c942aae155603550054828240c521ca90f948076411520f290e0482abc3f12002b06208194c01021de107c081204110200410e40810243b0a08410550815dc09ee020105c0828a40b4e0001062c833c41d021f6104b380ecc1b02010a8073c09bc06fe00e68557c2a9c16490aab852482a9c10ee08db003382c540a2a017100aa83b94084a1c09001b802043bc20f8102408220400821c81054082104045605ab0035828ea154f013f018140efe0182020f8480804041962025282afc03040abe04b705c48083c08461e2082afc1a44052e055e825bc2024096e089303b080efa14270e1100ba830a2077f0a01010086b040182036301958083c070602d50e58837040416033100e080f243da20ac903e2831c41dd20cb10398874841b420101069087d640a421b190e48879d41722075506f0839d41eb20f310f988324410aa04d1000081dfc0cea1fc504c4800241632026102008009416e20a7501df809d40f861d71054d814cc14260a9f054b81454154705230f9442a7e37020b810e3a831d408ea0f2903c8821c41f2202e2854dc6b94015203d1047b4284e37020b810f628331414250a97854b802543e2a0b150533822a2152f0a9703ff87ba418b200150fea872a403b20a0e854bc2a4c0bca09550f2a83b94084a0a41043883e4411550a93854983e440add0a9381e88050c105504b786b08082a0a67023f05f041f0e3f2a1f890ef24284e1c8a062901e880eda0f6706a10f504217e040209b3042f807da0abf03630107406ce018209ff8f98834840e620252848bc0304392204238e908108a108702010060870a43a6204f10d5a8000406760cf1043a82624026208890421874843d3203310eb887c241b1200b9043883ba401b2046906d08078400ea1fb500928738410b20fb503d080b543d0a08b9004881ed4122e0ee10120803940b3e0850848bc2e040502057b024087354034e0e8104d882a0411c208810dda877840872030083c1c724437a200310e90804040a221c01042483d24065e0782842fc30043c021d210080814841fc21c910f1083cc41122085f01c1803c40f9e0542852fc080411120a5e8543c08040182082f01978700412021d21008083f8439221e01065886d84192206eb019882224104e00008375c080401821cf10375429ce14021ac105da81de40f721b790ddc8159402ca03790f32835e414e60a87021b80f44122d04378e24831241cca0fa5007c8181c38ca0436848bc0304122e1f850541831940eae09ff01da8184401f20a11043082e04146a0a8f0329808ac3fb20dc103d082b843d420cf107408204412ce0aa10e0887614090208810e4081a040aee1ae084ffc28d413fe06530115871840366055f0734406ce1b821d950618806cc0aaa002103d9875c40aee1ff102208120414261c81000281acc10f20ae1024481b24385207a080d9c0804096201b30ee4801640cf207c284ffc249419f20d710ff88085c087e1c610115801ac0aaa04b10fec83704186201b304ff80162122f086f006042a1e01820a87048b821be10de0330848bc2a0c18ca09170547814cc3b6a06110320812dc01f2083503cb815520a6700c103ab81904096e083506e2838140aaa06050068814cc01f10a8f820480384090208e102208020404220577048142a2e0ca6022a8539c2e2414e60a878060836d4168a06410fec83194366202528539c29cc0aaa002b05138157c3b290a83879080e6a14e70a7302af8101414ff0b390f30429ee12861e60853bc280435820e390792879820d7f0737035f4125e096204968539c29241249018f80c78149a14df0403045981f5c108d077787c88122a076f1b8105c083b14358a0ac5026280314075701450f228265e05020f91001c8265c075603b703bb816d214d70f91041f4224e0402033904494299e362a1c59043d8298e1f22016a80a1c3e440285082b851f8252c136907838500808040f06083b0384820ac00010a5f8449800020c071c9104118180a14b71c91051886f443a420da1008086f84386208490ff88162416320e490d5a8000c14ae0e65022482164141e02b4852bc1d84036a1dc907208016214a7079102d941d5e01421fd88525c1e441496075702d54293e19120e49046841d5e1f220403047c86ad4145e0b1903ab86f42149705b30f5a8012438120eb5035a8390410b20f9100b58774405b204810e508149c3aa21ab502c8834c400720a79055a80ad2148f08f10448416ce3702)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x189047f83c02104f0827010042a5e0eb20708837dc1bec0c810327816782acc064e0a97015f807dc36c20c9103c480dac0fe601af011f814ec154e1d15039d80f44157e00670524812da00cf0067079442afe157e0f2906b882a7a157f0a9b025b835c4157e00950f8a82b1a096f1ca900ec82b1a157f1b81014082afc158e0625051283094001a00210531c21440a8206f7044087ac4030200ea855fc2afc3fe9073b81eb818a411b6073a8563c2a6c158e07150e2c822a43f120d7105248298c10f61b15070881cdc096e1e688563c2b1c3e521ee9062c87e24144e002b02af875c402e60aae82afc06dc097e088b000a879641c22073702af42b1e1ae21f8905248148c04020373014f8748400020fe1057482b1a15870a3f00b442b1e1f22082b0537816fa154f0aa70563406be065e01ae8563c3fd4157f048902af41fce025e07f2829dc08040262053b000042a5e152e023f055f82b1c154e0de500aa839141dca0ac28563c745407a20ac6855fc6e04050206250512817d4044a1c250f8a82a54184a0abf03fa42b1e158e1bf5031142b1e3702028105638339409ca0bf501fa80764069e0a490fc48034401ca03070f80838a411020c81003542b1e158e0707019582b3c0c82034504108245c36c2048905554245e35821c91048b874843a9200268311c77d40aea092906a2837d406aa0acf031142b1e37020281056381894144a05f50112875943e2a0a95061282afe152e1ca90e048034414820abf02058292410a2087f036342afe154e04248563c6e0417020ac304fa871d418ea05650e7282f9403ea1c09054b83ca4158e0aa706f242b1e3a2a1f89056341f0e050209990e40832040902088106d8802043e02002b00c48141c37520c510ed842b1e0502006706b88290413321c8106408141c0902088106d887c0403121ba90628876c4159e04748561c702415850aa781b782a9a15870b810d6082f8415860ac707dc83c44064e07070195819040f8608350ea4808fc159e0abf0e8a82aac3f120acb0f5483aa40e2a1ef504548194c09b60a49054742b2e159604d703b942aae01821b61064880c6c02920ee90398836841a421ce90f98839a4155608fa83b9c245c3f120ef50269835a209af1c95052c80964121e0877005487a14134e02170068826641b0204d68565c75c402e60acb06b881dca157f0abf03c982a9c3caa051504aa86b943d0a064f02d5825c408820681024082204061204090ec282a8404d50acf850980d4a0a770201019c81dc40a7608928565c35c4015107838e488189c0f05064f87c880fea157f0aa7058a42aee15761b608563c2b1c157d0abb80608190408520aba8563c6b0401821c910de8800c40c961d210080814443802097905908058412221cc103208330408520ac703274134e134e0a8b0329801fc09a50ac780978230215870a010d6081de40f720d1906b282a943af20927015282b0c157d0827819c8209a15871c91051886f4400621d2106d0804040a220865060080b8409421c050118807a418e21be10ed08198438621ec9010a8212402c20911053942afe36c20707024481904157706db006087e140292064b06484016e140206a1037a40c7e17020be10da287d840c320e8104f083fa413b106c78ec08138411c206b10158823d4106a0509024d819020f0f0a4101fd4022e01160a008327c13440c9e1b61024d87244146206410e908368418e2093903c381c3c0d8d008b806c8022c1e11062380aa86bd415ea0683051f41e1e140200c1024486d8409361c91051886f440c821d2106d0804043a920dc50590877141272016103c3804e405ea09c48327c030407661d2106388193c09121b61024d828c40c820da106e28188a0c9f064f04888126c0a22031e8327c6b040c82031b05188192c1b420ac104d08193a0ee70a01010081dcc3df20ef90252873d41bd20cf5026083a4400b503b3806086c643c4203b30320812241b8a0318855bc6b0401920b310e608250c37821e6081a1c0d0c10b504ff8015813fa07671ac10d8c804843c42064102108268415821fc48559c1d840de61b60802dc016c3ae208d5045280f443f1209a7054582acc358200c1027a801fc3bd20a130db08324409120d490198831c43a4209210f10819040db61ff905608798200b704f906c4821240be21d21008081444164205610faa8016a0ee7077303c983a443f1203d1040480cac0f8603550f9480ecc156706f3013740ece07660aaf82bb8210400820f8100158101a064f04b9019341e4e1d22079301b782aba076709a707488194c076604c3024983162076704c1034981e8c39220a938e9087004025d0773850483a440f270691054bc0cac0f87012f034941bee358206fb006041a4e09820693038981e8a01cf0281047a8342401ea1f748379c6b0401821c910018874840a220b210638824440df606408349c1d840936069283d1c6b0419221b610244832240ec6033b0e908248402421e2103208108406360fb9056083ba43cc20da10ffc81d54128509ef8260827bc380207a304804284e392200310e908144416420c71048880d0a00770c81001d83a120ecf0b89041940fee3812097e8343c120439421d51005940c9e064e0687039b80fea036709010798806ca0f971b7103e54162e39220a310e90836843c621da1071882a0a08671b7102198162a15470f7503ba41b9e38020b2100d9c059c154d04f782af813dc03660137048b81b9c15460767050981d84047d0a1384048224c142606f30772839141bca01550e048039a14271b810eb8835c40ae209710772839141bca1ae5058a81454084a1e8107c88100c389208ae8379c32440f1203d1037980dfc153f02d5054f41bce37020281044981cec01ce0ce5027286dd41f220d390020874e402d606f2839dc6e0417021ac5016283e4406fe073b05ba42a8e0e52005f04e08070419220f310103804043c020a5e8073c1d9c01ce037f054d4039e140202010d608039c10120c91019d874843632026f019580dfc0f4e) (ReplayFast.packedGroup 6 0xaf28581c2c0c3892004904c68063411f21f950346823941d22036704f582bfe10121e4100ec82bcc07ea0adb06fa803441ec200e10470813843fea006b0577c2ad43ae20f508581c2c0c0bd20935071482bae361a1e71011587ac4114209b101b3815ee090208e10f2087a3408120a4502ac80fd41d1a057b0322823943fea068d00ef82baa16070b810f3883a4406ce09eb040487f041f821e4100ec82e1407ea0af3058182a34368a028d057782bfc041f0df5006883d84081208eb0240872340bbd0aef83b880604138e089101e1837d415de1ff481e1c2f8415ee09670eb8832340812048d07a88120400821ff5060882234156a08e5006a827841a6a0d85004642c0e16061d7107a880f0c3fea020f056bc2ad41bea08e50e048034415ae1f61027542b5e17020ad7024082b7e11420d59060883a040b020ade856bc2e0417c21c810204816a43b220c0907b0816043e1a0619050883a04035207d9056b8195207871b550ffa82bbc15c70ab506fa82394381200d1057183d84078601048581c2bdc1bea0aff8ffa82bee15de020e857bc702401a21d810e408044c0902058106ac8304415bd020f85008083c0cd7013f02a583d4407e2066a8107c6b0401821c010480838843a420101069083f8436ca0cb101908224411e2033102abc1224366206c904108155a15df00c10db882bbc041e054a8579c71c43be21d21028887004180205f104d542bbe0f62020a83d9c3d440f6607a084f7c7a4413dd06df85c082f8411420c11036f83a0215d70df50573c03441ec104eb8275815ea15c71fe1027583c3406190adf85f0823ac3fea0f610daa86d140c32087f04f08239413a2030c856dc74c410fe1ff480dfc34c43a6206710e38806fc1da10ad784e88010437b209e08569c16040d6501df8f7882ad403bd0a1b80b3879c4143607938190805de02ee013e847dc0d0c19210773853b824840c4e0a06826bc76d43ce20325039282694054a070d059287a4406ce0a8f8f48874940e4a09a5015281c34026d09eb8f488235413d50acb869287a4412ad06c782f0827440b21087f855a87bc401ed08d785c08020407b21de1055f80e4c090208e1044083604361a1dd102d882a041ee20e8500c082c3411ae0e8082bdc00e406190533814082f8415ca02e5034282a14050a1c850f5287394118a0aa50e808091c0a6504e380608744437a208910442872920e37020105748083435e21b050648872443a4205c900f4807241cd10743874883e440e860aab038d832420e870201067880ce43a1a027b042180e7c0e8603fb849780fec06e61b61064880dfc04de1d21028482ba413121e99042c836241fc208910234805ac11ce1b550092819643d620181027140fee39220a310de8815e43a420da10080834840dca1be10330870c410920179052b821641482097b01fd81ad4055e1ab5047c81c7a055f0b190e98805cc055e0468838fc2e040fbe05270740808ac090204cb0ec887ad40e3d092f813c824ba0e87032503a180b2210870bd903a781ae20e870743042140e7e3ce204b9016441d0e1cca0c490d5a80ad41632090d022487f1408d20633049c42aae39220a310e908368400060939052741c6e040200c101a980a7c0e350843810080304067208430db087244146205790e90836841a421ed90f18831c4381a1da10686824e402f20139046881434121a0aab019d80cc4078a092f0106811e4112206d903a1871843962010d071880092108700c1028481d840912085905558210c39221d21063880cc439620eb48421c08040182035301b9832443a420789044480ba415d209890fac836241fc200b901988036401160891023483ba40e621d31003a83ed41b420d210d5a822e439c21ce90f9880b540f6a0e6903d08210c07a20091008c824d403121f8101088120411c2039f02bd8783404820ee1070680f540c190aab85558009e06e61d21050a833e4056d0aab8de880404042a05bb0567c33e414b61e9882c5c08d43a4a0a0d019287e241d2204c104098161c0b1606b505a28085c087e0a350545817dc39220a310e90836840b921be10e18824e4159e091783b08295c1c92061a8567c2164097603cb02dd8270e15c2048900e48234402620e4900014162e0b16010f808787a620b0f00a1075a417de04de0353025d4204e3ae20183049087484180208130eda8281a021f081300878100c098205f701b9874841fc203d1045981f5c0b0d010f87c4817dc021e0373042c874841fc203d10513812fc036e019700c48222c02a60587875a80ad4153e1ab482fbc724414621bd102bc874841b4201010690837c418e21c31048a87b241092017901e8817dc07260859072081d843b9105f782fb86cc436e2048902c381b2410b20a39025f806dc13861ab482fbc0304066203070d5a878540bee0859025f806dc138709c300cb40c1e3a620611058c8224408d20455010683bc210271d7103b383e241026018282c5c3a440d220353051883684381a1ec902dd86cc436e20489036483704147203c502c54188e08aa03308557c03040b2605bb019fc3244067e01c380e1808020b27048902c94157e040200c10383819040abe1b31006480cc418e21d210e488070e36c20c9106448070a02e70d310fcc4172e36c20c9102448172a05270c8901494157e0c821b3102b14011e008e1b808563c6cc436e20360854fc7bc40b8504b783c8816ce006e05b283d9c1ecc14010abf8dc0802041f02048100208774410820223074240a9e09e202a68491c7024124504cb80c08132a0e770481060642a9e0c820d61032086cc401920bc1010342a8e010204810758810341545053b82408728408820081016c814da04b71b810220836c404b501af86c0826520fe71dd102a081204110204410450832041245003b852082ac41302003b0ec041e3e0f1e00c08075c064401d5043b835081b620a7f1b81014083554101a010681b3c2024064d08f38479822cc06ce053e8491c2e043b020923021d40dae01020d39047fc6e040502))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c78e0887614090208810e4081a040b5600228321c25cc0c8606cd0e0887614090208810e4081a040d8e05ab001182cae16561af48321c0804186a0623067880ce410e60c2500688190c18121d810570875c416160b4c8439c1e6c3d9a04db826d821cc390204810220802040b5604b6826dc204409b61f2104c3805ee0ae2001a8439c30243b020ae10eb882c2c1ad1079b83218008c0f3605aa8311c080400021f790e328188c10e60f3905ea805ec1ea200f70e3883b4408aa1d2106d08092c37c20349046f4188e0182013f0da88700412021d21008087d641d9a0fe10658837540c4501bb8f7487f54002a1ca900dd80344015e1d7103218008a0c470a890448873c40c4500af805781dc40c860c0905708796416170b270585406fe05020be10e2883ce417aa1e2900bd87cd41b0a00f701808278404721b9103348081a015f00af0321c190c39010873833883b443ea21df106d0804040a2206610e88817c410e61f988057c2e04181205810057406ee0d9a03550e08834c403be01bb024087de4390201bf0eb88008a16470b23059787ba418b21fd5000a872a4084e0aeb857580d52037f0a010338806fc38e20b370ef84109e37020281006882b9c09d60bd101268109c0cb70e4d032d804241b02044d04c981aca084f0b8104c583a0419e204270f2c42cbe165e0ad30006805a4396a09b50066825bc16970f9104bf425be0ae20971000d833c4084e04cc8569c0a0415a6096f0626829341696094c8569c0a043fca03e502a682d2e01a20ae7027582f44049a0b4b058dc15c412e20b1b05698006a16970b81014081bdc13160393003d83a04006e03010e40816041cb20481042880b541b621acd0ed8425be3702028104b781bdc16960b4f8312828941d0a0acd042842d2e1702098b0740833c40b020427059dc0e04390204810220802041f220b3a85a3c77c40ce109738600878043a4201010e38824040a96013f04b94109e04020ab5043f87194047200010213803be3c021d210080871c41202013f07a8425be37021d7102b8825c40bbe001b0f4081604088204810e4081acc12de0d6882efc2e040502084d061282b9c02120b1b01848177c0d650b2f850082cbc3ae2057104b8803bc168707f5052687f9412d601df00dd871c43be201bf0fbc82cde3a4205110166870040be204010d5c807c201df1b8101008006c3d020cf1022081204390200ef0161c25ac38e20ed10fa8877c43a420da1008081444180203490330874440be200010161813c411220b3704da803341a621f790fcc87a2403e10b3782c08302403c20a890fbc86e9410fe1ccc8077c7d34199a074d04b7c2ad410fe0f51011c825ba165f1b81014082cbc167f0b3f031282894001a06f707c883a12167f0b3f07c8803bc03761af5049482cdc15e90b3f859f86bd412520af5037b80e4c036e0f91029b42cfe09e2087f07c8813340dee0b3f02408720400460d68859fc110401020b3b877a814dc1ad100ef862682534166e09b48597c7d3416670afb07a642c8e170208cd03b882bbc162e0b230587c2c3c16660b2f0ff280f94019a054d059bc25ec00450b2f85978760439020c810240822040882008102a082cdc037607f50d7a824a40a6d0b37852682cda03770a010e98834c403be01bb04b5806fc38e20ed10593874841b4208650df0803bc0de901bb809f86d44380209010e90804043eb2052106748098403750b378626814dc12990b2f80c082cbc35e90b338eb882ccc03c201810d7a81534129a01df00df42cce04020b330dd287d343a62096b0e3887d443a420101060087444000208910d7883d3216670b330e4081204088206c702d542cce18120ae10593825ac1ea20ab503a642c9e04021c710ef8874840a220c010f6c817c400020b1f022486d340b1106c783fa8293403be0b4c8587c6e040502096705878102401c2057102408238408820f950594819640b560fa9031282894069a1d4d06a68281216471fd5000a87964156a087f00ef808e406aa042702d7c2c3c3a421d7102d742c5e38a20b17059181b1c06a90b23859182c9c09961af502a682cbe129a0b2b80ef835a2164f028102708320411c20881022681504029a09410f268710216471b810100875c41c9a06710326871c43ea203090e908040409020c010e8881104000205ab03fa829343fca04578edc8170a162f0811058b8202408ae1d710579819c208af1b81014087604390204e106408120411c2088100408113401c2054100cd8093402121c4d022887104006e0c4d022b80f92163f1db9022481b62163702810e4081384090208e10220811340b56084d008442c5e3faa00150589c202408ad0aef87c482bbc38a20f910fea8005408af0201057982c640a9609bf0e00800043a420449022b426ee021203010228826ea161f081100898760215df0aef07c881b1e3faa00150575c077c3cb1096b87a8819c41a62096a8577c2bbc1f221ee88577c060415e60f9101aa8005402261d8105778796216170ab507a842c0e3702028106728139417ea004d065287c943f1a0f8d03c683694371a0b8d01c682c0c1d2209eb0333c3e4403b105c78500803041ea2067102c4836243a421c010f6c831c40662020d044881b640b8e06668581c2c0c161605e9049a838a4131a0aea8585c79c41615007b8010801ea160f1e41037d42b9e09d60ae68585c3a4406ce09eb0fe083f043c8201d905c280fd416161c09058342c2e15b60809057982c2c03020b070091c2f8415ee01230fb0875c43b1a0f6107a88102401c20c4507ea87fd4156a0481047082204394208e50608871141b1a098503638264413c20d3507c2816341fa10b0b858382b7e01a20ade8583c37d43fea0afb840482bcc15f50adf827583d843e1a0619050882b7c090205a90ec8806a413210adf856f82e0209d70b810204823ac0bbf048102c08177a02471f6104b381024024600e0856dc063411f21f9503468239415b60df5006883d8401c208e1027087fd400d60ab50eb883d441012) (ReplayFast.packedGroup 6 0x9430549c2a4c3c4109438d60819041582012f0e0086fe43a420da10490872440eaa1e61064887fe412850b5f81008030416be1ec10760830b4085a03e90e4886f443a4201010e0082c8402c200730583c0284105900738d60804bc1182073f00394165e35820d610e608208410590b5f81008030416be0b538474803a4005a076905a9401be35820d6103208030c0ac209610080801ba16a7009f0748822441fc21d110e90804043802084900b0804bc3fe20b5302c442d7e35820b5f06da802841e4208b504f48165c1f720b0683e1c30c43b910b0781e6875a4160e07c30e9087244094e00c10fc282b4c13ee1ce9032f804ba0f870b0704efc74843922037e82cbc03040b2e1f8504ef80f340f860a0b000580dbc025d0a0b85058002e178207be8505c6b0414160bc1000541f0e0f861d7104fbc2804040209f7077c87f34132605e30248836243a42036484fbc282c160e09f7033d41f0e1fea07c301a2879a4169a1ff50fc481aec09b20ef503a6824c4151506bb826c81aec3bd201ee835dc35a400fe06bb0e7a807be160e1d210e4880f8a160f1c010600804bc141506bb83a6824c4134d09df8d60812c436c21c910de88748402020b2100b08730419820a7e83e1c6e0417020fcd03e6827d438ea0c750e7282f9403ea1bf5023a87e240f85041382588372408261b6082cbc03040b2e03310638832c40e621d210080834841b121c91048087cc4079a0c9104c98277a0f87002103e14165e0b2e1d210e4881aec192105978d6082c8416621cc0836bc6b040182071301988081c18e20ac10e9082484058107138060810a40e261b6085afc6b0416be06d707dc86f040b2e0b0700f780ecc0c821d4902b180e2c06cd056385098158c03f601c281d9c78840766070681c5c07ec180202050e908368412420755053d407be0e2602c104908748418020b210638807ec03dd0597850080804379a0bcd02cb40e3e0912038e82cbc165c39221bd105098748402021c0500b080e2a0b2f0b5b0320875240b2e0e910213832420b2f04fb0e90824843cc21ff907488324216b700c10f10815843a4201010e02805843cc20405027d87e1409120b5b0dd8875240b2d06d78d6081b5c03d6061303b081bcc14fe03e9066081e3a0c2706130105c082c079901f781c9800ac0c7d0b07858381daa0c27061300fb82ada0c27061303258190402ae07a281d9c189c03f506d7824481b5a156f01fb01b341b5e1d221ac10db0872443a420b210e6082084079a036685afc280404021ef9077c8773401760b5f024483a440c2d0b5f8105875a203d71ac10060824843a420b210638807aa01771ac10de0802ec16be0dcd00b0836840202093902b081b5c3f890b5f806080b0416be0641024783584156e03b285afc03043c420ab78e908701416420c71055b80cc2017704890dd88752406320641005d824e216b700c107f88221436c10b5780b0829ea16a70a1705004282e140e0a0a8569c03043f0a0e6884c9c280404021ef9077c811a2166f09fb03a64109e06360ee906d08378410b5038b8202879820e1f1ac1024486d8439220a310e908368412f20b21049c87b2409a21cc1038780e2a0eff1ce106f0873a40efe07a1073442cbe026206d88057c21841422044a80f7c13040f46070700f7425be13c2014b82e6874a40551076b826082aca0f3f1d7106b881a7c114906fb86c4821243a4201010590831c40ac206fa81a1c0d9416420c7101a14184e0c260b31036d415ce358200c102b986d84192206bb03cf874843c4200b903208751403420dc503b541e7e01820b21063880cc4010a01d703cf415ce01821c910018815cc3a4205110590831c41222014a84cfc080401821f6907b481da436d20b6904cf81c92160f0b0700fd4237e1e4208b500aa404ee09120c8901988083400010b078600878043e621d210080834843c420f31039882c1a03471b8105c08068c011e01690040877841f02048104408010439020a81042080e043b020d8102c0804ea00c71b81003180a020aaf05570d604046e358208210782803c4398207b101d08046c0a610b1385f087b9413c2062f84e880b5413b106df836f836140c5d07f385f087d843fc200d50550827841b0a019a84f7c27bc0fe60b13046f80d9c3f820fc100b4872d41f22098302d5825bc037f044104b987d8409021c8100df4237e18b20fc101b342c4e06ce087387e082bd403be04cc83f9c1fcc3d9a1ee903c882cac04020c3501b38136e12e60623067880ce409b507f3801081fcc3e5201db061a8080406ce0b2784b98188c19e20339059382e0400fe098b027083a0411c21f610070821cc12ce1c5105894076e125201df077a41fce06ce08eb84b9823ac15d6030f0321801fa061f1d7104bb871c41da21f510ef8874841b4201010288870043c620c710ed0874440be2098701878188a11d70201061a803440c460cf1019c876e411d607f30593c75c40b56097705938110415c204810e4081aca0fe70b8101c9801fc0fe6098b001b813841d0208e10fb08113401c2087304dd423ae170208eb0eb8801fc13161c810270827341d0204810470872843ec21c1106088038403b508eb84bb82c9c3ea20ae1008081acc11d61d110e4082734112204810e5086d5438220c1100edc0734013601da84c3c03041a6201df02e1838c408aa0a8301984076e01820be10ff08112c151a1c5105508796417a20ab506c2814c403b609e10e38822440cd21d21011c812ca096f004900c6823e43f2a0b228585c1fc41ba909bb8dc080a0417a20f610f9a826ea0f3703090204827ca1647036704f587f041f821e41029982c8c037701bb0006805a4396a09b500668316412e6079b00df81b3438221d850240822041f221dd10340877840b56053680dfc0804186a00d100358188c18121d7102d580ce43b720ae1022081a0410820b27024082204008206710204836441f0201be83cdc72040902044102d58190e1f22097a80ddc06ec0c861fe503cd815320c870643052681e6c1299)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b029f87f8408d60a188407c6b040502036705c48203c1f1203d1016a87184378a0543078880cac04f6072703c18209c3dd204a902bb811041ce2068104208120411c208810020810240b521d910dda81ab415021d8506c883e0401360301045186ca40aa204f70068879641b8203bf062c87b94063e01a904308112a09ef03550f2c8370418b2053f021c87e84002a0e1103ad8217c36c21b71027b41a1e1d22068707c48025c03460de901e880d9c1712034301aa81e0c09261ee881a1c1c9c0f061ee902df831640b27035302c9816ea0b7f01b7025f80e4c3cb2088b04e780054108e1fd50f78816fa012f0fc10f2087a4418b21ee901e8806dc097e039302698169c3cb20f0104458273c06aa1c51000a8211c3faa1ef10e988170c1fc204238e90831c4018208f3012941a1e0182068707e0879043d220c590f7480f44036e04bf01c98134c0b4e1e5907808222c139e03550e2880054108e1fd50f78874c40b8608f3021183f820d0f01a306f480f4406ce0b89040481c9c0f061ee90343822ec1126040303eb87f543a62045702e182abc14bf004f022a819ea0b271b7102c941a1e06aa049382498134a029f1e9100d1c130416b7094305ad8187a0b4f1ee902d38316201ff0235041d8111e3f820fc10f208111a011f00c1050f8017c0342008f030a80cc2011f1ac100d6815143981044782238023c01fe1de1044082a0407a2022b00d14111e07a20d7107c882b0a07bf1b8101ef80a02093f0a010638832c4093e1d21008087ab41b12090102234064e05020e5901d880c04020e019300404183e140204010e0087484142a0d8903074041e37020281055880904020d040787c48101a148f00c106c4821243a420101063887444148e03308405c0a0406020ead040540f7e144e01b7025f80f7c03120ab101208053a07bf1b8101408289c036e04bf078081cec10a20e5901d880f7a0e770541037b822043d620c810265423fe3ba21d3902408010408820081069c8273a0c670239058c8184414721ff1031981b221567017f02a842c4e07b21de10470822040d5a0d910589426be190200468479c2c64147208f30556826bc05590633831987b2210770a490748820ec10120ab281e9c0f4c1e0208ff05b0811840102073b0e5640f4e05021f8105a880f4c195a06868559c2acc0fc6078282d1c6b041f8a03c90ee441e0e0e0e0761013780dbc39220a3103c1874841b420c010f6c808c412f20b21063886f84386209390f648168c010f000902568021a0b470a01010086b040182040102d180cc414be08930000808340c9207d303e1c1b64398208ad07e280f240f8505a38d608372407061cc101c780f241d921b7102d141f8e140202010f7c83be43b9a00ad04b483e443582076101378185c14621bd10114838440c220da10080814b4014a1c0d0ed0824e4042a084903c580c6409f20b450564833e419ea03c5072087ed416e1083b83d38212e09ea084b03edc3e440fb50573825c815ca0fb7040303ed4212e1f22084a8285c12e40e521ff102b98163e0b1e0d8883d3c1e9c06cd00c780638042c04820f0102cf8710211e70489047941f6e0fb6050a8479c28e40f95050b81e88290412f6002f028581eae0456004683edc0a0417c21dd1016c8024c09021ca10f5a8020418221d5103ed826420f4f0809013d80dbc104e07a7044983e44116e07aa83d3c1e9c00bd07ab81e881eac15871b81056182904080608f283d5c0804170203530e488748418020b210000833c402620dc103d582cde166e022b0740835a41482097b026541c9e1fc201790e90834840af203728413c08040182082703c180cbc06fe0c910393820ea06d71dd10e9c812040082044101b54024e05021dd1016c874e409021ca1002083e540d520b290040830443aa20d3905548026c13220f0100c48024c0fc5099f81008030409d208e9007487da4025a076905dc87c941ef21d010f96828b436d20b69039987e24133e0b89052486d040982094284cfc267c368204c104a18187c16420ce10e908368439220de1004b4267e046a03d107c88100c0ba6094b04cf822fe00c20fa1070883a44117e08908399c3f043d22073302e0828fc36810097874883244012e049085adc3a440f4d0a1381008082e1e5a1d2d00004250e1402020105af871243b6a06f101da808a41286072d0d9686f34179a1ac1010583ee401821bc105098324416b6031b01a1805241dd21d2106d0824841bc21e610ffc8124214271c910de88284c0e7e1d2100808701416ad020b81058724400621d21028882c8418e20911032080d1c0799020b8db0812240415094385008080412860b2d0f7c83be43b9a06f90d7c80cb4194a1fe90e96834b4094a1cf50f38838440c2208a50296802940ed600bb027a81c0c0e261d7101e8807dc3bd20a13055382aea0e071e2102b0824443a4201010288831c410920031027c875c407a201f702e5877a20e271ac10060819040e26070307dc81cfc095606d68381c6b040e0601eb03af4250e358200c104a180afc125a0057049d8724414621bd10018874841b420101028882c8417f2016104888190419820a7f02cb81082057f0201006080afc3ae20367027483da4025a1e2d0f92818b41c5a1d01051686da4045a0b690f388384409ae0fa101e88268c133d02bf815f81a4c0402066f006040afe040200c1015f819be36d20b690d60819bc19221c910de88748402020b2100b081d7c3981066f833786b0406ca0b2100f340afe018202bf0db081c1c0c820429031d81d8a128702010d60803041f720943039f80c0c00ae1b6106488035c00df0d610037819041ed21e2102d081584051e1d2106d080404092e1be10ed08058400e602c0806bc0804358200c1034987c940c5a1d01051686da4045a0b69070081c94168a04a703208123c106a0ac103e080b0412420dcd0e908368417f200d701cb4129e14021e2102b08748402021c0101b280584118202c10248870b4044204008039c258404420b710dac809821287) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d2106d086f843b42093905278000c04c20cf105b883e441a62097b038f86ad20c870cf1032183e440e3d0377827880dda04a70a010d6081de40f721b79012982fc4124d0b33850086b0417120037004080f643bc20f81024082384110200410e40873540d5a0a8106c88210401360b3303bc81ee436f20bb90491831943fb209270129c030438e20ed10e908368418e21da101cd8094a16670201006080c7c166600f78474803a41ed20769017c8248c1d221e7107008160c01ee1dc107f08744414e21d2100808047c38021f5101f88152a16670a01010082ccc3df20ef9049183a443ce20097867a875a40aaf08090285836240bf208490e908368402020b21063887b243a2202570e148155c148d0257812b8030216670e910f3882ccc1012080f0080803b43c020b6d067487db41eda1d110de8832c40fa60afb03d3c2804040200c103d382d1e11221af104788000406621f790e7882c2c151205f106ea8144436a2076d05a341e9e01820239012941f4e000e092303a6418ae3b7206228003c74c4130e062f04484016e00b606d880afc1db41ba9062f81008030402761ca50d9282ba436710b13810087bc4156a0b1303d9c138c0f4202e903d942cce0456092304048203c02021b6d0f0082db406da0ce90eb6833543a221bd1065882ccc199a0afb0e6642cce16660af50d7a80da40726074d01468275c04020891031782c4c3e9a04e3076482ad402be000684ebc080417021c29009d86bc400020771072483a0413ae0a888317c2f8416261ee50271827840f12062e8589c094c01810b338dc080804170200c105f082ccc15f60d69002380a341ada04cd05898266e11221b71027880cc4000206690678827841d020181069a83dc41fa20d8104cd42c4e0182013b0e5281e24364a0b13019842cce16660afb010082e04099a0af30315822443b72000103b883924054e09d70740418ae040200c10db8813c406620001044481124163e005b802d8171a063f08590f4c83e4411af0871046b4275e0b0209d680f1c078c3a2104fb8100803043d820ec10616810b407720801013681c34116a1e7107488018e101201ab80cf872940356016681c1c74543f120a49028781f6c070508638e5882b1e158e0330823dc02841e42074c81c1c0f44040200c101c187f0408f60f91043183a4400c6078b8f60878e4185a042d01dc820040f1600570e48828c437a21d2106d08040438020939010a8212410120a01020181f5c08da0b190285823443fe20869070a80cbc19f1006385008080400c61fb9060c81cb4083208090209809bc39221d21027d8168e0f2200188031c267c1012040303eb817ac1076056d02aa80d8c14e6026e82f5c280435820e3904b682164356a0761013782c64146205eb04684218e358200c106dc816e415321c990fa083d04137201b90f5c83ae415aa0d15038c83a4410c606cb816481b2c0d71047b805083c843a6a09e90536876d40f220899041687704079a04cd0fec835a41f220eb5023d80fbe19ea043a823dc269c06d6040301e98209415b20b49023d8140e021605030780805b43cda0e6d0fc08120407dd0383810080e0c0cda002d004f8018a0707082701c183a440b4603bf051a83e44063e1d9502aa81d5c0c5609fb03e940c7e1f22009304fd81f4c063e062b042c8106409ea07a68315c39040c55031f8f4c8006410750093805083c8414da1db506b48202404de1bd102018024c02021c41042480f4c132606b50436810ec15e903bf87e08790402d105a3874c81c641f8204f707c88168a09ef00a1044c4168e0c56093b872082d5413f709fb04d38100c124503838100803043d820ec103f480ee404da1c6d05f483f041f220e910360828c400620da10288870c412220383030080dac38820fb10ee480f041782093a81c1c3c841c82003301c18168c1275078b87088184418da078b02364209e1f2208268451c1fc4095a01b48413c21c401260d4083e9c1ad410da0c65007f4248e045609228551c0a0407520aa301804143e0a1e0a9a8305c182c078207d302a1410ee06fe0809021d41a6e08aa069a80cfc3a44101e019f0e524128e09460a00809dc0804027600c08235c0a241cd108d384698730216170a01054482c2c3fe106e386a0800bc032509d3850d80c9a01570e290115802ac1ec1046383d8835840049050b8748811a2109f0201019c8213a101f090100994183e0502006d03cc801443f59007b8e04801ea0ad708610508819140ad60f008597c280404020469017a87de408020001035082cba08771c91051886f443a420da10080830043db20979049c808541092020103b0828ac09a208870000804c40876072f0468812b40c1d072f85008080410d206a1023481b640e5d008f8600812840c0d0573874881ca40972057300478203c138201c1002f81bbc1e620cf9008080f440a1605cb86588172c16320463000c8274c1f590a738e48828c437a21d2106d08040410ca0c01017081284380a023100f4831c437c21da10330870c43d92021504248058414e5074385c481d0a0eff0c710774874841b421c9106f0832440d36077e84b3c3f940cc21d2106d0828c406e503df81e880f7a011f1c910de88748402020b21063881f44011d043b85008002408f2043b067c4018e0c5a099e82e7c76540192095b02e74203e142a07ad0e908144416420c710dd68023a0d0f06870eb88053c17020be106f483a44101e040787e08790418b21ee901e88169c195204a902bb8289c080e0441073881a043732048104708220439421c81018487e0408120b990ec8801a4175a1d990fd486ed40d5a0a810ec2836440b32022b004d822dc15520063006881acc15420581074087d8412ce1fe1037180eb402161dad0e94820340871006381aa879640c661fd5029f81544365200390031809540889053f85c080a041b5a0d51040580c040a7e05cd02d6810e40f5209d90fd0870641f5106338308874c416321ff1052386cc4091206328405c2e0417c209e100e8826b41f0a) (ReplayFast.packedGroup 6 0xbb8fe083f043c820e99039d81c6216470a01010082c8c366a1fb9037683a941f5a08b507c8802ec0e571fc107e0879040032073b020c402ee10c6086d03c3802ec083108638e98834c410c60c208591c2c8c150f00a1045a83fd216470a01059187824150e02ed0e76833b4064a092f013c8180c0e550a87850080804150e00ad04f68229413260277034f8362401be06fa8591c2804164601f90452802941326052d07c8836240bf208490e908368402021e310590831c43b421d1104c38059c19ea0787027a879040df50b23859180c940bca0f91039780c9c0e260b8900aa8294c3a620aaf0f2a41cbe3f820fc10f20879540e7609548591c228c02ee016705914228e14021ac1071c825b439da0ced0d5a80ad41f2208a3058c81d4c0bd6050b0520825ec08920aab02fb4228e3f820fc10f2087a640e7608588255c13ec11c60325015283a94114a072504d283e441d220aa784ff82a9c095608df8790874d414da08df03c3825541402080903a980cac0ec2026f021d81d6c39220a310e908368418021ed9011886f8438620c310451810040e5e0887019d8128c082508a3845182802095704ab01b3820241482097b03c38055411ae05930f2a412ae12aa036705c4820240f050aa78eda8223c1c22036700c381f7c3bca0b89001c82024154e0abb8520825ec04560047029d87ad40b210aa783c1825520e27032705c481e0c0a6f078704aa427fe3f820fc10f208795413fe0954839dc1cec036e0393029b414ee3b22053b0ea84238e358200c1045a82ccc1b7205b907a0826e4037208e30019c7f041f821e41074c81c641f2209ff84bd8235e07e608d7001b4238e1f22086f038c83a4412ae0b8901f98238a10df0e910f3881c6e101209cb013742cce1666071b043783a4414021e7104ff800cc03f20cf507c8802ec152f0787027a41a7e04f2069f02fc821241b4201010df082e94152d00bb813781bce392200df0379400ce14020201001986cd43f720c19043683e440f0e041903b0809bc0de605cf83188107a00670a010d60800cc14af0e39031c825b439da0ced035a83e4414ae0787042c4295e14ae026f0404824bc15550a5781008202404de0a3105558368406721be10e188295a07e7028105f087a1410e201930ee880b6409021ca1035482ca401020c110ea882aa4013600b300a580fca10df0a010d6081de40f720b7902b682ee418ca0e910f38821bc17121c09040483e4414a6098302e78155204a700c10fc2808340b6d086f840480b3a0e370a010d6081c6c176a077903dc86de437720b7902b682ee406f21d790437805ce016208d907f8807ec18021d210fac8148401a5086f8f388202412ce02cf05c4828d410de055500b98046e14821d21008d40b3e059e0530808dc7d640a421c91014f80dfc01a61d950e988063c01f1017384bc80dcc14621bd106d08040437c21da10ee2824e4122a1f5105418271414f203af0e308276a10df00c101378724414621d2106d0831c43b420a83043740ebe09e20c89072480ebc02e61e14838dc79c41d22071b04ffc00b40ed20f7902c18072c0dcd071b850081c6c03f2027703a1c20241325027786c4821243a4201010590831c40ac20276838dc28040402071b0d9a87ee40dda0256838dc1c6c00670367050dc20241435071b850086b041c720f25031c825b439da0ced00f687bb40e360b89001b8020409021c81040480d8c0abe00330f4c821643d0a031e838dc1c6c1012036303a1800cc0abe08590f4c87a1413fe0eb4838dc030410120743039380d8c11220641038d86d243662076b01984218e0a421da10e908368416420c7102d0809da16670a01010087f041f821e410f0482ccc1dda1b350fdc81bb40e5a0419000c80d0c10da0e910f388095e079a00c1012b82c841e621d2100808148419620862812bc059c04ae1c2904788046c36620d6104108081a04af1ac104108730408c605210ed0874841b420c7103f08095a16670201006082ccc04a6071f8474803a40ed20bb907bc83a443ce2080904488106e1fc21d110e90804041642016704074094e04a601f3020d4064e38820d4101208064a0837041b0ef481c7a0837041b027a81c7a08370343067a81c7e1d221e71038f407ce0aaa1d9501a1831920e3f071f00cfc193c0d36034303a641c7e0e3e064f81df8193c15e9071f838f81a6e35ea1c09052941c7e068606b50404805dc02ce080f0080803b43c020b6d0e88832c40f4e055786668063e1f22018f00b540d0e381205b381c9816ca04a702530473c3a443ce21d690fec835a4040208e70f4c82024136e09cb00bb8059c101e01010f00833a41eda1d1106588001c136a062f0448813c40c8600008473c3ad411ce034300b38155c11221d11008082024101d05578100874c409e208090407804043c0200010678873341f220557038f40d0e04020b21079880c843a4201010690836241fc21e01071080d0c112108e78100870a40c5e1aed00b382c841e6203210e90804041a421f5906c48148419d20e210718804fc0742036101f8809840ee20b59047387fc20c5f080904e58203c02021e0107b682bb41962013b031781a6c033d00df806f8059a0aaf0c81035b822041cb203b102a08041c38810253812982fc40aad03478f3882bea0aaf0a010d60803041d221e7102ab838e412da02ed0e76833b410b21e99040480d1c151a1c290f7886bc411e202b5055581dac06621ee50d9881224394a078905ab830043a421f59029086c64149e026100f942d5e04020b81000081dc41c920a4f049c813b41b42010102fc82db4055a050b03e5823b419b20b5701158068c1d02041b0e4041dae04020c710398874841a421b190f988293c0001034784ff822443f62011e84ffc080401821d310db8813c4356a064304ff800020aaf0a01010082bec3df20ef902ab4239e1f1208e685abc2f84114207d90240801043b220ab28249c202402ef032100bb8205a0687013f01bb42ace37b2009b05594068e045609d6808fc3f840fc2)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa01038983bb4366a00de8389c0d9c028e00df010e80c7405da051d022c878740cdd024783bf808d43d220247038981a94034a0ca50f9287e341f1a0da505af4091e09d208190ff4834643a321be9024c82d7a0e2707130654812a4048e06d70d6a80c54094506d7836b808741e5a1d2d0eb2818b41e3a069100f541b5e0946071d0d8e834b41aca0e2d022c81b5a048f0b1d019681594025a031d0e8e83b5416bf069104434128e09460b5f05968347412ca1e2d028e824740daa06d7834881b5a16bf1b810f4081104108204810020876441f020b5f07c48091c11321dc101e68280406ce01470387807e4132607bb04a14128e3daa011d0e7a80594145a1e1d070e81a4409450b5f81b3813fa048f03b90400809b4100e09428389c0d9c084a0325015281454114a0ea5038683794134a0e450d7281c940982071283bfc1dfc1fe90367814082f8415ca02e5034282a14050a1c8501ba86f543d4a1ce5025282314154a1d010680814040b4a03670fe083f043c821e910123814ce1c1206090504836d4116a022706b8805c206cf01cf07488135c14121e7901b382e240a660b5f06b88286c02e10b5f85af87e24047d0b5f840482d7a047f1d15011f80f440c1600eb87c4803ac1c11014b83488250a0367010100d9414ae050202d90e9c8728400821d51069c8164409e6052a83f3c2f8410e207e70f42877440cb202d9024082384394206a90594830440d621d5105548052c13c200b3030e828741a1100ff807f8079e164a1f8904d1419be10120683074880c6a0d071fc107e0879043d221e99042c81a0c0709069382608157a13470a09034382c9209af04c1006f4165e043a02250e96870943e2a0e910557c20243cf20aaf04e9807aa155f0b5f0e8a87e2401be036701c1c6e0405020b89011f81894144a0a950e0e83074389a041d042682074395203d107c882e04104a1dd1032c8150405b21d3902408238411021ca100208228414aa0c110226832043aa20d3901158026c032e018904c881e0c0ef7003f061282904099e0381075680074391a1fed07c281dec04a9023f815f80a0417c20783011f80e0c079f0d29029483fb43d9a03cf01e8829040eee025b8ec88294409020881022082284135d00eb83c8805ac3ba20541037b8120411021eb100758096a08671b8105c081f3413ea1c750e7282f941e52006701b380f440f0606ff80fa8290413321c81064081204110200810f808150403120f91037f80a0209e70b45027942d7e13a600df06f281454084a0171072286b9416bd05bb824a822543e2a0f15038a816ec13a60b148379c1d840de61b6082ddc7e2401be08a90524835c406ce0f9103c1806640e0e072701e882904153e0a7f06a08716406a60a3102dd8368409121ec902198031e0aea0b49056c8031a153f087b01b5823fc3cd21b1502ba82a7c12e90a7f8f428064a0d7f06290e5481afa0ebf1b8101408339409ca07ed0df6802540d2a078d0dc681d7c14fe00df00ec80f4406ce0b890dba87e043e02048104408228418220c810208808ac3cf21f89004d82e040f0603f505208132c07020e810e46816043fc20b850daa82aba0ebf075f053fc274c1dc9075f806f80d3a110f00a1045a87fd4110e0b4d05f6879a43cf202bb017781d7c057f0629035f41d7e1dea0345049880e0a110f088700f581b5c1bca0d71079487434128501eb821280bbc081506d7815d8128e3a1a094301eb835c40d7f0a090f9481afa1287023504a14221e162a0d71045487434128502bb828a805c41c8a1ae5038941afe0152031a82afc08d43a4a0942818dc28043582070f0389838e41e4a063904b6873b419da01ed0192822d40b1603850f3c803040df61d710f388279c1406031b0338819040abe0c910db0805240e6e06bf0198874840e620d89069087cc40fd5055f851886f441b4201010e06821243fe205ab0420801041f020037052587a640abe0b1901f640c6e1712031b0e4886f443a4201010424816243fe20a6b047c87e54356a02b50fbc811240005031b83a980c6c0576076a82c5c162c01810713838980bbe046a013704a141c4e0e2608b50eda82c943cf206fb0eb881d4c0656031303ad87cc405de031a8389c79e416bf0b5f037d8274c164906fb8255871240092098d00c6823e43f2a0b2285afc75c413a60b2501b3828de17120a6b0e24828da0e1f1d15038782d7a01bf023505ad42d7e3cf21f8905af829240ee6069f82e980a4e1f22040285afc2804358200c10343838e41e4a063904b6873b419da01ed01c28162e0b160a770490805843a420101063886f440ac20c910db081904029203ba82c5c2e240b15070f8050877b43b6a1e79038781dcc1d6a1e59009b82d7a0ee7023501c141c3e3ae2070f06b8874340ee603848387c08040182077f05af82a440c3e0b210798812bc3a4201010e488780419621b61038780a4a0eff0d710f2c4051e14021ac105da81a940ef207b90dbc815940ada0965068c875941aca0aa50539c05941af208090167829cc0549016f80b78051a14e7075703838030414e6031b01bf832440292077e8471c0e0c124903df8fe083f043c821e910eca81554124a068386b881a0c3f1203de8167c08043a2a08b5016787f041f821e410f48876540aaa092504718213e3ae21e710521871c43ea21df10e90804040a220c01017080d943a221bd102f881624109e0001003c80714165f07a10fec4238e3cf208e302d9c01240b6502cf84f5879c4124a02cf05c487054165e02778eb88280c14850b2f8471801243f2a0fa504498277e14a6008f04ef876521647020100608106c164605d78f6083b04185a042d0400809b40e1a08b500d54106e005a076907bc87cb40e4a08b5020d8160a164702010d608030416460db9014c83264137201b904d2802643e3208b507c8802ec12ae0b8904498179e0bce00010224876e40bae04a105c8837b414a61d2106d0804041d320d89015b86fe406da0b2e82f3c2804040a1e0104df83684020205ed05c8824040bcd) (ReplayFast.packedGroup 6 0x99f8255875a4133d04ab81b3808d40ee604aa84cfc267c164a1e9105ad83e24154d099f8343879641f121e9105ad4053e029e08a884f5c22d413d60f8904cf822a43d22055e84cfc267c3f820fc10f2087a443c120c590f7483ca43e5200a90292837a4395206bf03d3c059c3ce20492835fc1afc133a09b704e58203c1632010104df803b416da0ce907b687444196207a70059c0d1c000d06bf81b387f540d7e00b3061a8702401a2007b05088720409c209cd0f3882bcc101e048104708728402021c11060880384039a1e01066a87444033a009b0ff08112c0dbe1c5103b881fcc124e004f000a8374404a60ab50734402ce06aa06cf0f2c41afe361a022b00db822843ce204810e40810240d7e00b301aa41afe370203670219c03440865099f84cf83ca40a4a0de9035f427ae13d606930292427ae0b2e09eb0349837a20b2f1ca90f488165a13d71b8101b3827ac3ce20f290f94802a4115200df051a87f041f821e41062c87ba413a60355006887024036e039300d782024101e010100768780416da0cd50e88832c40f4e1fd5050881c3c0a1f1eb10115813ac114204810e40810ce13320d81033f802aa0e1f1b81014082f8406ce096f803f8720409c209cd02408238439421c11035482ca4182200e100e682aa401361fe1022582a340dbe1e9d0eea822440ee203010f4081ce41d3a1ee504b741e9e0f4e1e5884e9c06bc01670afb0f2c41a4e3d22069282ddc6e0417020367011a816ec09f600b30fe083f043c821e0904e982cb40d8a1ac50562813141a3a09650f1687274193a0e4505ba82274116a070f02198143c10120d4503b7805dc02ce080f0080803b43c020b6d0e88832c4068a07a7019340e0e10e206b68287c1b3c06ce083b8f3882024136e09cb00bb8059c101e01010f00833a41eda1d1106588001c064f018f0f22410ce06ce0b89001b8020407b2048104708720406120a4505d6815643ce208090579826dc1396080f008086db43c020ce90eb683db43a220cb10219830d4068e004b83178012c112200070daa819143c89043381b48351400f60935030780d14162601448387c70241a8a06cf01a24274e17020be101b3812ac0d3a0a69065a86c741a5a0d65071682a7435ca0259052c822d412f609d30e04877d409b206cf8f3880d1c035f080900bb8059a13a71b8101b38274c02820941001b8020407b20f8102408238400820eb102d8821040de60aa380688260415461e81014e806ba0de703670431c266411ea0d8100834274e37020367053f877440cb204810470811040d6208090f38805dc02ce05730111c77d401a20999047a8360404450573857d8136212371b8100218246a016701470059416ee06ce051d022c812aa028f0b7905dc8051a016700b30596834743c5a00de8059c0d9c09561b1d0696838b401bd04238f168247401bd05478dc082e043a2a0687059681b14158a0cc502628347412ca1e2d048e87274193a00df014080d9c3f820fc10f2087a4416ea089d03148236c07a20547021181c2e3ba202d90e9c81204394200410040830443aa20d39004d81c2c01650423814082f8406ce002f86a0800bc1cb20301004080f643bc2048104708220406121f810ec882eb41b22018907808026c1d5a099102c883e1413c209d1012a4151e05020be101b3803440ad605470283c3504005e0e59028380c0400f600810ef0804641c5204810440810240b521d910ec282644154201a9030e82f420a8f028101b3813ce3ba202d90e9c81204394200410040830443aa20d39004d8062409e6054702c841a1e0d0e04e9040c87fa41a321be9006f80d9c3f820fc10f2087a4438b2019904548292407a206e30e9c821ec06d608ff00208211c0aea047b0f34825d41a720a9f0e9883c041fc21c51021141a1e06ce1e7903b98238c0b171e9102c54238e06ce00a90471814940e821b4101c2813bc0d0d0aa786f286b9409820367055382c920ebf00a10f344037e01be031b03af80254101205ba806fc162c0d2200df0e8c816ea0637021d0fc6874641012031a83afc2024057e088703af416ee110e05ba8151c2de4028d02bf85008080406ce02bf0d9a82c743f7206ed068e83cb4363a011d024e86f340a4a02a3045a80aec1d4902a381b380a8c1d4a0d7102b981dca05471d150f3880d9c3cf206fb0eb880a8c19221b6101b3815c412e205ab022081a041082048104408010439020309020482a043b0a0f810115800dc13a60049047c83eb410c6086d01b381bcc091204190367823ee13e60d49000c4274e06ce0292815fc0804057e08b502cb80c6c13a61fcd0f388264c1b1208490e908040406ca0b21063886f440ac20167047d40c6e06ce031d01768147408b21e1d018d40afe06ce02bf010e80c7405da051d022c878740e1e0324815fc0d9c057e0887059680cb43a5a1cf50452837a405770d710f3c81dca057f0597015f80aec065a0de50fc4835c4086502bb81b380aec064e0b2d0696873d43f12083a8193c0c9c3cf21f8905248143c37020b8101b3835c407a203830d6282b14018a02ef01d5c38440c2203aa8177c0bbc0f060727044e82904112605930f228217c0689059381b38063c0b260b74842fc03043a620b19042f8127e11221b310f78823c4093e03308177c351405de0713008c80d141f220dc105ba80d9c01e7016b0ee8803cc0a5502ef814080d9c02b71c8106408141c09020881060887c0414a2009b00c48014402b50713803581e0c113902bb845280aea057f0f2906f480afa0b17023500a5c052c0982058b006f81c4c064a02a5045283a940e4a02ee806fc1a943e4a1f8d006f4162e116a099f035280694194a1f250fc68274a133f0a010d6080d9c133e021d071c83c940c72096d004e87c74063a02ed028e83de408b21e1d0e76833b403da058a84cfc28043582036702af81de40f721b7905bc815940ada096505dc8759414e70d65053941c4e3a2a071280a5c0ee41002080700a541c4e098207130016878b40c5a0e2d004f8267a0e27)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36705918027405da0f790400878740cde03250073812ac009206fa8073c0d9c3ae205ab022081a04108204810440801043b221d8507c0800dc01ce0f9101b380fda01cf0049047c87e54166602cf8d5a80ad40d6a0d31075a87bc4156a05c300f1829e216470a010d6080d9c1646077903dc86de40ada0bb901dc80594028e03df015282024059d0b23859181fcc0576072503868039a0fe705150524835c40a4500e7815d8039c009208f90363817940df61d710599818ce02aa0809031983fd20df70367039d83e240df50b3381b381e6e12e205ab02b88110409021c8103cd4045e05020be101b3803ee0aa209d1041c8278406021cd1070687f840a6a00fb008b42c8e3a2a0b230f5a8012438120b33057d82804040207f30f7c83be4012d07f387c88096c09560929036783bd204b703670eb8816ac088208410240801043b220f8104048096c061f098f00c3800dc02de030e84c7c0a04131e0be0812dc0d9c09170b890245820fa15f7020100318030216470201006081b1c164600638f6083b04085a00628591c0a0417c20b2305998039c1a52052901ce86f9439ea00df07c882bec0fef0b8903fb8096c02510afb8dc0808041702080905798272c101e01010db68780406da0ce90eb6833543a220cb1057d824a406d2087103f9806dc123e098b001d819dc3d02048101f282ca4140a02a90476837640f120e810e5281dc40912013b000082c4c00b507f381b381fee3ae2097102d5815c4088204810e4080c2408120a4504f9828440ff506778dc0806dc04b6091f001d8195409021e810ec683564026a0798857dc2bec1de9096b824982bcc0ce2062307a840c3e101e01010f0080c3c15e6096a8187c7d34061e0ccc8599c0d9c145a041b02558062e1f12018a8591c23e43f2a0b2303b4828b40b060fa100308106c1fc21d1107c48748402020b33042dc2c843ea21d7100b3825da16470b230e7a8216a1647085b01b3814b4014a0f9105998095e12e205ab02b881e7c08820d8902fc8212409021d2106d080404390203090204878c418e21da10e88827cc130e0cf484abc280404020367077686cd43f7206ed039686cb41372011d015d83a9403ce095703638039c031a08f90fca8095c16460f8905994095e06ce097102d5815c4088204810e4080c24081209f3012b4039e06ce09eb8255816ac1082004107c0800dc06ce0a6a84abc702404af025704364079e131a1eb100d8812ac02f7097100bd41dce0ee6098d0d86808ac11420a810240822043f02040903408778403ce09b902c58149203cf1ac1006080d9c03ce1e9102c58255c014f0db90f6a80a64193201b905c482a3c0aee00db03298273c0312009905aa87c64113200910f7883c64014e05c280f3c1d041a4a1b410492837a4070a1f2900f3827ac3ae20845026f80d9c092608090579819c41ea21c510311802ae01560354826fc2e2410660f89040b41dce0ee6058b03a0814943682092506f48037c3d2203850f948079c3a2a04df042dc06bc096d04df84f5875c409be076704048203c02021e010576832c410b60200826fc08041f1208170407804043c020aed06588216e09260af3033883d4410b61e5904698700409be062b8e90818ac0355085b8100800041912085b00d54205e102e016683b9c0804358200c101b3836e40b721ed5054c80a6439320c990fa083d04137201b9075c834541a4a0acb04a9c7a440d220a8f05c487e2407a20a2704a9875c40aee0ca90254811041ce206810dcc8120411c208810e508720406121f81020482e64181a0eb10ec8876643f5206ad0ec2836440b32009b040d81d6c15520c910db081e240a120773067882ba4056e001b000f87484181200e7033b87674013207f3001c81544101600d504ec41dce0e2e020084d1c7ca413450b3381b382ccc0b2f0049039d42abe37020281010e81894144a05f50796874b43aca062d078e86b541d22024705578165c3f820fc10f2080034184a07730581c79c414c6042483b9c1dcc14c70d71052480f4414c507738212806bc1f220809024982bcc1396080f00808780416da0cd50e8880674196207730450826c4090208e10ee883ac40b6206d30581875c40f120f510338872940c460253828481fd401a208f483b9c2e040ee602530509c3a0419e205810509832241c921ca503c4826541b6204810758823d403c200d1015381fd204a7036700c0823d41d6206b104468120411c200410e0881964091a06d305a6875c40d9e04cf833881fd438a21c090fb08112a0ee70201006081424394a078903b981dc400020889057482624066208910db8808e40fea1c090267875c41ea2067102c48094c1b120663046941dce17020be1036883a040b02099506d8812043ba20eb10ec481b4c05a21d7106ce83d440ce202b103118267e01a207f48581c0b543711046b825b80fda00ef0af102c083e6400ed08d3850086b0404e20a7104694094e358202530235418ae1b12098902c44188e358207b101448730202bf015f0500425ce1402097304bb871c41da21f510ef8874841b4201010288870043c6204a10638876843a2205f104c38188c0c5604490448807c40bda059d0200817441741068781b381a1a09af1b81014081a9419ca04e500d281fb4194a1bed0f9287e340d2a04d7077281e9c160504d7826b808d43f120b8101a780f440e021f810f8081204110208a10640808ac01be02a38fe083f043c82038105c280fd40b0204cb07404135e03b21e91026b4091e014208b50eda87fd437020b81012383b14398a00c5072280a8c1ae2031b8fc48151e1f2205468151c0a8c0c5102478123804b40c5a0a2d039280aec368202a38f488052a048f03670123815943aca0d6500b280a9407be02a28123c0d9c048e021d0f8e80c7408b21e1d019281a0c0635024785f680f34048d02bb81b380aea048f024701b3879e4133e1f890487822940a2a0425006f87a44164a0687840481bea133f0ef505a680d9c133e0d2d0d7281a1c0ee608e307c487a44110d) (ReplayFast.packedGroup 6 0x495044a83464012a1d190f8a812640e2a067f04b5c25ec00f6057500ef879a20cff0a7304b9c13a410321fe9068c8746437d204990eb88205c12e505478539813a41a321d190df4812641d22014f02a38037e14e604e9040c87fa41a321be9024c8037a0a8f0a73024a82254012a1f150fe083f043c821c5900cc8151c162a067f0eb8816ac08821e7102408102410120a730274820643fd20d190e8c86fa4093201af05c082f8414e604e90f5483aa410321fe9068c8746437d2049904b581b3e15e6057503388702401a21c5107b0419fe0cfe0b8907c880d9c14e60495044a802543e2a0715001b8050412f600810ef08120411020eb10ec482a0417020be10368829cc05ba0495044a802543e2a0715036e826a405a206cf0d8680d1c0aea00d1006581bcc157f0d810d6e82afa068f0a730274820643fd20d190e8c86fa4093203470f3441b3e14e604e9040c87fa41a321d190df48126400f61e690367815d20cff0a73033f870240aea1e690539813a410321fe9068c8746437d204990367419fe3ce2080901b3829cc09d20819024a87fa4112a0d19004a874643e2a1be9024c81c54092609cb04db8059c101e01010f00833a41eda1d11065883e440a76097b00c9877440cb2048104708110411420081007082b741236011904c8819fc0aea00b30339c19cc12e9067f8dc082e0405020be105398220e05ba0ea9024a82254012a1f15038a826a4110600cb0128836040cfe01a882a3c29cc092a00950f8a812640e2a0d7102a3429ce14e60f8d06d28091c1d2204d68539c6e0417020a73060a81f34163a09f50e3a8737418ea0cdd019681594025a031d0e8e83b5417ca024705f080d9c146a059b0eb88052c1ae20de50748879c401be1fc107e08790408ea01f5056580aee09ba0c8d001b8020407b21de102408238411020eb102d88364411ea02b104ca876c41b3a08dd04f042b2e10120f9105008080401ba08170fae8203c1eba010103ae803b436da0ce9066a8744436ba0b5d04e480d743aba0d5d02ae8257402ba1e5d072e825ac09c70af301b483d440ce2065d00af8297404ba1c5d062e8117410ba005d0fce83e741ff21ea1019c8071405d21b0502718171a02970f290f4883a440295059b82cd83a4401bd059b81b387f041f821e410f48811d403ea0f2907488166c155f003700408120439020f710d86826620b37059b06f2879c4155d059b814080d9c002703d10fc482664390204e106408004c090208e10440836c4010206b10f80806240b360301072c86ea43b61059b814080904049a02b08557c0d9c1bca0aaf04ddc0124131a018d047c87e5418120815020a8720409c20c81024082384110200810226803840a8209bb05f68077c37e90aaf81b381f9e1f2207e68539c29cc384a0a950557429ce358200c10539836e40b721ed5054c872643e820f4104dc806e40daa0315027b828d41d22059b074c82b2c0e321e41038d80aec0b1705ff069241c6e134a1e71038d8269214e70a73045a827a4048e058b048e838740cde07408539c29cc3f820fc10f2087a443c12014703b98108c1d2201b283b9c3474363a001903b98106203671e7900d94051e12ca0d6500a3406ce37020b8100d982cb4358a02c50262878b40a3a00c503148227416ea062301eb80c6a0c470e450f388188c3ae2013f0e00824043a420101029083f8419d20cb107c880d9c0b76038380248263411f21f950f2280514130e0d4501c1801aa0c470f91040480d9c15e6049300b38203c1ea2067100808780419aa1d1106588188c0ae7087102b9806ac16521fa90240823843b2203d904ac824ac006e009b0f228164412e6003900a2406ae140a0785001c81e24028a01ab04bb832240912013b02db415ce11f21f950f22825cc028901b380d9815cc03ce04b703b981164392a0686825bc72d43d32068680f3c7b3410b20687815d81a1a0ae70e2d02e081dcc0f81068781b381a1c0b5605710220839c40d020841024082384110200410758876443f520d9107c0800dc0ae601e7004d812dc09ea0acb0ef4412de096e09550f3883e4406ce049300b3811aa096f0acb0f2a879c41f2201af01b3812dc04b6051f00b787024136a09ef0066415ce17020be1034e829a404d20cb5069686b9404b20a590f3883e4406ce049300b3815cc020f1df50068821c411ea02a90d948041a036700a90f7481dcc18b10687815d81a1c35ca0259052c879c41f22036702dd8242e12f6098d047c8242c00f6079d026c8077c3be90423838e8247438da077305f4429ce1d22058b05398108c185a042d048e820041c3a0741002b80aec37a201b303864108e04020423039680afa08470423037380bb41ef200de8373c0afc0ed20a2d0da080aec0e4a06e7029fc79c43a420fe102c140afe101202be8539c28043582036705da81de40f721b7905bc815b412ca0bb901dc829ca08470b2d068e8108a028f0fc10f20878243b2a0acb02aa4091e13d202468565c1a64004207738dce81dcc389206f10565809b41c3a058b03a0879c40cdf02bb038642b2e15961f2d05168162c36821e71015d81c9215971ac101b382b2c013a1f1d017682e743c3a066f04d1c79c406490acb8565826e4023a058b0292879c405760ea48565c0d9c159609a300b28051c022f03df0f3880a9215971ed501b3879c41c22061104d2802643e3203d1015d8289c0056063f0565875c40aee0ca9025481d9c08820e71034086e64090208e10440872843d1a03090fc081024148a0b990ec487644066a00690eec876643f521bb5035682a043b0a0d9102cc808ac0136036705548045c00ef0077029f8007c015d09a38f3c879c40b1609a301b381fcc095600ff04abc16ac111e0f9100c341dce1d221e7903b9808d412ae0b23008c82634045601e704c7c228409021d9107c88263a16471ac1006080d9c164605b90f6a82a64193202bb04d2827ac009208f90fca81b1c0df60b330345c7c6401321d7105aa834c40d16066106d083b4414f20ab5044c42c8e3582))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10100b88700410920a490115806c41142001f024087dc43f02040100c487c44071208090004838443fe1035f85008080406be1c91051886f4404761d2106d08040402e21c01060080b84069208490524808ac036208a1000f812043ee21f8102008062405ea00910f88824c40712080901ad87bc41c2204690000807143bb9035f840480d4c044e0e0881a5c0d2c06de028301008060406be022f00b8808ec06f5022f8117805c40302035e81a5c03440302020901af805c4027e1c010710874841a421e2101908108a06bf03d1011380d7c1c1103238e48800c43a42051105908244405b5035f8dc0808041702080901a987244146200310e90836840a220c0101a4824441dba035e8163c28041d2202c7019180d2c14020201036882024065602730e4887484180203370ec081384043e08e10fb881ac43c920401068486d440a1202d100b881dc405ae00008139c09cc062e0eb1005140c8e0092098d019140b6e00be0edc8191c2804062e1c910e90870043f120322818bc09cc0d6208e1027087602058f1b81010082e040da202c701588342415620509018b80b6c041202fb01398724437a21d2100808700410921c09011d80c2a05f71c49017d805c404760272816dc0b6c05be0049011383824026206c10109c08ec042502df816f80b5c02e2023b0db083e2405d60b8900a540b5e07a202270ec08382419020131044081b043e021c910018874840a2202e1048883b74171202d700c480e2401221db9049886af43bb902df816f879c402e203d101138382402620247036040b1e1d6206b1024082384114204e1011587604381203d10104805c4047602c701658748416420167013f40b1e040202c70117c3b743c421d21013fc79c404fd026b8eb8809aa033706d106848066c05a100838d848100204d71b810100803041ae2057104b8805c43d020e910f388110409020309020483ac404d60209011d809cc003e0cf100a58059c16420f310e90804041fc21e210f00832c4000204f10448824c411e20abd0d9880cc20297014f013fc280435821c01059083b7404fd023b8e48800c43a42051105908244408470167076e408ce37020b810fe083f043c821e910704818241412021b0115808cc186a04230eb8835c402e20e910f38808ec029601670590874841b120082811dc08ec045d0423850086b04044e0d6d002480f4412620171021183fc40de201fb0600878043a4201010e38814841e62016700078090a08471b8102118087c3ce2025f011b86fc407e21e810220839c4090208e10184829141d6205b101a08098c04cd024f8000827c43fe1026385c080dc40b0202b1068483a041f6207710d688098c04021ac10e3883b443ea21d2106d080404180202e10590811c43a220001056586bc414e208910e60874c41ac20bb10124833640579025f8dc08080417021aed00a58059c3e7a0f3d0df880fc416420ce1079881cf43d021d2106d080404367a0441029083f8439c21e010dae82cf409020c31019e80c243aba1d3d01a0834f4397a0d5d02ae8257402ba1e5d072e814f4197a04bd042e801743c7a025f07b882b840b020acb0740822f40ee2023d0000870f435e2043d04488077400ea025c812fc080403c2001f05b8833c409e200008211c2e043ee20d8101d8876c41b6204810e40877441ee201810740833c43ce2042305c48052c02ce0d41059083e243a420d89000486d443fe1042381008108c04bd000f8500822c4016205690378807ec001e0c010102809c43a420da10e38873841ea206a10eee408de14020b810f38808dc0846021f012782b840b020e8103b881d440802000f0e0086fe435e21d2106d083f843c421ce10448802f41eaa01dc8211c280404020b81006087dc41b0203b10200876c43802090106d8874840202048107f0878843c020cb10e4083dc403020e8106788000409e207738448823c4028f03310337c6cc401790237850086e04046e04010fb8809c4043e0f510e3887484180202e1033787a0413020acb07b8419be1ce208e102d8819ba04771b810eb8835c40ae2097100b887a043ce20e71034082384110205b10540824c414021ac1011d809c41ea21c710e908300405c2066f843882b2c3b61014b850086e0417121aed0f9e83cf40e7a1b3d059e80cf43a7a0d3d06ae815740296022706b8815c412e201710f408059c1ce20681067083cc4064208e104408368402020d2102d882a0439c21e0107108100410e21db10498809c41597020105c082b840b021ddd074086bc40ee2000080a5c2804370203d10498805c402ce0b21079880c843a4201010690871c41fc21e010dae8388403f60c310200875743ee2027104ae805743cba0e5d029e8052c3d020971055882604056206b10470819641f221c4080a5c11041ce20481047083ac4175a05b10fd6824f4027a045d042e801743c7a014b071e818f405620a3d0ed84052e0ea21e71011e829e4387a0c3d021e820f43f3a003d0fee83f740fba0a5d032e86f7417ba0891012e80f7406e20f9c82cdc053c180106f383c481e12048f0247001840d1e0a220030806fc748405c21ddc80bfc0c0417c2009b04c88164403a2017e8093c368439c100c386ee87b7209af1ac10da087a441d220691004f8770409ae0a9101488730416420ce10e90836841fc207110e70822441c22067f8f6e819fc362104d7826b8224401860e0100938024401bd00c3806180d1c029e00e3850086b04164200e30e6081bcc0c421c2106104030e1ac2064100618788406221d2100714135e1a2202478288824441db900b38fb0878a201c70a010d60870041642040100718177401bd06f38d608037c13ba0edd0f30815840202016081a3c76841b4205a1076e419fe14021edd07fc8077201bf0edd0f6e878843a4202e080a7c74840a8f1e21076e429ce14e6075f02a387124131a0e910539813a41a321d190df481264029e00df01b3c7e24162900df8539823e4120e0975006f87f041f821e410f04871640332080907c880d9c14e6) (ReplayFast.packedGroup 6 0x273813986b0204d7026b03044003e00fe1d94813fc6b0401820abd0d9883f1406621cc10478809ca05970b2100a5c748405a502eb8500825f415121c2104e240c2e09360edc8229c053c0d2d041f81238053c06e502df8060831c405be08f1019840f6e06020d5102a840e9e36c20c910244832240d57014f019d41a9e39220c908135c0a0417c20685054280a14390a0c850242809aa0d2f0c7101008030436c20c91034b8074e0182017d076e8074c3a89029b814d800020d470a010d6080304085206a3006081a9c0d5601ff0338417ce3b7202b881e3c04e43cfa09c48041c28040e120f090e648020a0c8f1af1044c411fe1d22047f032380f1c0a8e1d21060080a7c00a503c78e48828c4006205790e90836840a220d21060082fe412220179002981904112204f102104191e026202470323411fe0bfe047f01e3830040be5047f809880f1c3db21c0502e4811fc113105f382f98014a01470e9100b14116e08b60036830dc1d840c3503c78e908724404dd01638241809ba098f00c102e4831c4098d05db8600808143c021d2106d0804041fca0b9104808176c080205ed079c839f208ff1af10d5e811fc08fa09bc8243c121c3d79045b85f0802043bc204810440876441b22009b04f0874a40ca9045f8db08120e00620511048882af2033702390fcc4121e1742067c82b3c71140acd0513833e87af203ff1f51017dc04040ac20edc823fc2804115a047f04de40dee0ab21e348155c7bc43bb9042b824081aa41652042a8117c280404021ac10e48828c4006203a30e90836840a220d490e00830040b920b210638829f406920f49048882af41f8a022f0e6080d2c39920cc90155816f4060a0401000081c243d7a02f501bd405fe05021c810640812041102008106088294402fd00c38dce8030a05a71c910db086b04018201210f1082af41f8a02d28237c3ef43b7a0ea1023e4087e043e035e8061c2e0435820be10061811bc3d520ea90f3480bec03fe0167058a810fc01a209990520822a40a2501ff8d608030416421d210e48804843c420abd041a83f14084204290db08034417a200e104708138413320a410348822a201870b8105f081a74196a04d9017d8030c35ca1d2500b3802a416421d210f1082af4106a00d100ff8290409c20d09047081ac20187043f00ffc6b04018200d104cc8290401520291054881a4439820b210e908724402421e210db082af405a704290210411be08de02d300ff8030c1fea0167059083cc43a4201010e488780403f6037e8061c080405f600c30e90830043c6202e10e02808c40b92036904e48121c357a000106448202406a6049b051882af41b42083505fc8066c3dca04828061c6b0402421e21055e820d41f8a04210f728066e01a203cb05208720409c2048104708704404fa00e103588792415421c7d00cd40bee3582056900fd83004040a087d0e90836840a221e210e7086ba405f603690061411be3582029105488730416420f310e9080404392201210f108780403f600c1055e81084085206910db040b4e01820be100ff82c9402ce06310f6882c843a421c91009087884157a02fb021087b9408521b6107c480f2c39020c8102408220418220a510169407fe0796043e8109c084c0661048785008121c35810473864883524026204e68241c6b041dba0abd07e28108208570aa903c24121e18fa0ebd04ee82c4408f9047f805a81b6208ef0f8901f1827a403f60c0101028780410fa1d2106d0804040a221e21003e83cc43f7a09c90163c0b1c1db903e381f1811da003f005f00d0876d41db903e381f18724400621d210288824443cb200a1000f83b7208ef00c1023b872443a42023102e4831c4139204c787de8131a08ef00c10db0832441a920131019881cc41a421f3106448013a021708f100ee4086e040200c10244832240662021b0000410be01421c9101d18748411e21e31017080da403b903e78d60835243d7a07bd04de4110e37020281022180f9c085e1e8107c4811041ce206810dcc8120411c208810e5087e0408120b9901cc810340b521d910ecc816c43f520a8106cc836440b320f0100c48042c10c20461004886ea43f421b9100288314408ee00cb05c0811fc090e042b0241411fe358200c1034c811fc075206d10239810ae17c2042b05c082f843c3201ff023780ea41b52045f022d813a410321fe90f3486c54033200a10f7883a44089e0d49016f8058a089f03a302274117e17020be1022f80f1c17020be1005180e9c0cd209e10f5483aa43cd21c5900cc82f44014208f101ed876c40f2201e103c4822a41d22041e81d3c6b04018203a7017d8114c3982030b01ed876c40f2207890648872443a420c71019887524157a1bbd005080a443cb1030b8266805a4014203c1055e4114e01820b2107988748402021c9106588114a05f71ac104f4807ec157a0edd0f0083f1402020f310e604028e040200c10274823a401d20f6903b48170404561db103c88135a083f1ac1020f8028c05be1d21017d80f0439820ce107988368402021ce1067480c2a05bf1e31017080c2e06d21edc817dc20a439221e2105de83244077a06408051c30c4060a0231018bc74843c420abc820fc1b04083e1c91061887484046102d7808c82642074700c10e48800c43a4205110638824440745034b8d60817241642034b0ede4087e14021cc90155810041b7a07088135c28241482026a819bc724400621d21028882444003d027382de87af206f71c290544408be358200c107e28372439820331035e835241379021b810680772003f023102e482c84139202c681afc280435820a91014887304164203210e90834843e120e21006c83c240fe201bd020040e8e157a03a28109c08343d7902c7816386b02069706bd0e6040b1e1d7a0abd035e83f143981026b813580b1c03c2034b002483a44044e0e09010980dfa0507014f0e0040d2e1d22034b0d8680a0c06be001f010d40d6e3a420372810dc08ac04360e0901bf4007e14021c910de8808ec3a42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x300839bc6f540fdd00b385c08720409c2048104708228401c200b3074041a8e38e21d21016f40dee11c2037a8185c28043582030b03bc81ee403fe09d48185c0c2c0d45068f81238015a0d4706a30347879c404761b61064881cdc0d5506a3811d8015a06170201017c873e40615045b832a804a407c2045a8185c32240615094f8d60803041b7205b90f6a82a6405321c99064c87d041e820ed500dc81b541b4a04990d6a80c540b4a1eb9075c82b541a2a094f0351818dc3ce206af04af8215c0d220912831bc20243ce206368351c0a0c027d0637815b87484380202fb031b4257e1402095f01008744437a205610db08190408ca06a3044840e1e10ae038684a7c1a5c1349029b81008700412021d210080872443c02029a840dc080409420b910e908368439220205014d41a5e0d2e1c4907088184401321f19040482e0417c2081b0678800e4129e03d104a3804c4048e0c90840dc08041036012a8143c2e0417c2044103408210409020881002082e643b220a8106c883e041d02022b004d800ac0022055102fdc7f8413a21cd104f041a5e10361f8901e881a5c0bf602870eb8835c41a4a0691023f81a640402075b064881c5c04020989032b411fe04020e99023f8156c02550287840480804050e0647034c824dc12660d25049f8195e0b120453817d821220c8f0e990323811fa050f02010095c166c000105fb8524800ac1a4a00810ef083e040d22048104408010439020a810420815dc029e0b810e0083004046205c90029833c41d0205fb050080804373a039300c0827241d321ae10098811fc15c2007900e48178c1cc2012a834bc2634045608a105408120411021f810340877840aee002b04458062401320091044c87bc41e32014f02504207e039608908489c0e1c17120247014f40e1e070e1c49050086b0412260729040f81de40f721f05034b80a1a103f1ac100608207c08a5091382f78244c0cae051a81c3c6b040182038707088207c11de05168303c6b0408aa0d490241809cc1f8a05428229c0c8c0e5204530303423be14021ac1032b81de40f7203790ebc80a7c39220a310de8874841b42010104bc80d243b8a09390fa8813440a621c1500608202419120e49018c82344138a0163047740e1e070e08cf03a38226c0cae08c300604226e0cae089b027341d1e1a320d6503a34233e0932031503a340e1e358200c107c480e1c0972081f050086b04119e1c15032b8225a119f0a0102738114c119d0387806080e1c3a2a0f910692824941187029f01b780d8c39220a310de8874841b4201010600825e412720215042481344103608c3030881f1c118d038787c883494070d0747806081d1c1a2a1f85044d8229c1196029f0e48828c437a21d2106d08040438020c0104bc824e4042a08490268808ec118502e7814082f84150a028500b8838241ae2079101734227e1a0a0ef0844dc280435820729025c8114c0ef207b901bc8799411361c1502988074c113d045381008030406460c910db08114c038d04e78394812e409ce086b0303872443a420b21016d41a5e382a05310e3887d443a4201010de881a5a0c0f00c10394812e436c20607010141d1e358200c1040f81d1a070f092501c341d1e01820809064483924053e03630e48828c43a420da104bc831c4127204d1019880c640f8f0dc5055e4103e1ada02bc82a3c030406620c7106588748402020f3100b38151a070f0b25032bc08ec053d0857842b80ed409721e71032b828043582038703dc86de43af20d79020787f620fdf0281057280b9439ca07ee836dc2e0411420d590740800443c6908238fc082d4409021ca106088754410a7009b02a84159e3c4a056700944126e1c5202bc83f7c231404d50857850086b0410ae06a503bc81ee436f21bb904b2834643e0a01650f32875e41af207ef01528126c101204e70429808041dba0abd05c48208c36c21b590232873c41452024b036d874840a420c208411c030439220a310de8815e410461d2106d0804041a421d71062a831c43b420661042481ae40fa20179019881f1c05920ec906e28319411220605045c82d1401f20b7d01be8399410c20a110332811a41e0201250fc080844090208e1053280d4404ca0746824dc03043f0a0809024d4103e3dba02e10e9082f643c42040e824dc214c040200c1024d80d5c36c20c910dac86c941a92089107f0834443a420511043280b841e921edd0ed28036206af0a310018836840a2203490ed082fe4122207c701ab4126e04021c29023281e9436c2049b030b8724437a21d210080837c4094206b9077883c643afa040f816483b7206af0abd021087564145203568237c11bc1401060783948017c08a5008380608352406620e05055e40d7e140202010d6080d7c0ef207b90dbc82ee406f21e6500418724414621bd10018874841b4201010288837c4180204a10e028315418e20a7d0df0876841092016107a483c240e120607019c83924081d060781008030400020607017486c141992067d0202800141672075901cd87af4066100838100803041922029f01b980dfc3a421f09078480ba400020205033d83684364a06e10e7087b743b49035f81008030406be1b6905b48187c16420ce10190874841b420d210f84872441bc20e210648809bc0922008301694013e040200c1002787d240f4a080281afc080406be061f0590833841e6203210145874841b420101069087c24392201210f10837843c020e2103848087c019e02e9026083242019f020100608000436b21d59036081244157a1f85021040b1e357a02c6813fc0804358200c1064887244146200310e90836840a220c0104bc829f437c203490ed0877141272091504888134404fe00cf03e787304157a1b3101988785404e6020d000083224078e02ea8067c2804358200c10e1486dc409e2033101398033a04ff1c910e90878c418e20a7d013f838c2048702010d60803043a6207cf0e6082af436620331013980ed4041a0455000083a2419120d7d0fcc815f41511) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15062c80f440072028104b1815dc08820681042081204110200410ec8836441f02009b01ed4258e0c7e02b30f748258c0cd203a28227c0804089e01310503c0e1c0001044f8ede809cc089e09c884f3c279c140e062705018292c070a0925051580ada14970a4b0352802543f1a069503c686e3412be074b077280d3c04961bd10080821240b12055307c887e241492056e8525c292c17120edd0dde802843a6a0a6d04998292414850933849983ad40496074a8499c724437a21d21008082194046205c90590829f410920589049983ad41402074b01f3827241d7a0fbd005a804c4049d0a4b850086b04146a0a4b000f808741c720f25031c80274063a051d0e8c811641a021e1d0e76833b40fd6032506b880d6c06fe1c910de8874840202086502e4821243b7a0ebd02c4804c40d86086700508020a06b71e9901ad8296a0fd708b50e0a83b7206b70201006086d841922035b0ff8816240fd60989033d805f41f6a08b8800fc28043582001f06488092c0e9607b90ddc87994113e058901adc0d6c1b11089f8100826240402029f000080814113e00c10102819ec1b42017d0d9282e441e31001f850086b0439221bd10e9080404180202e10590821243fe20589000f81ee436f2055a81ddc0804131201c504de4007e3582005f050f86ef40342001f04d0833f439810a4b85c082f8414961cfd06ba81254112a0d190e8c87c541e2a071504af81d2c162a024b06b887e2437a2010104248162411da05530d8a800e40f320d5902ac8120411c21f81073880f6411150a4b850086b0414961d1501e8835c40776021d0792818e4063a051d022c834043c3a01ed0f76828fc39221bd10e908040410ca05c9042481ae40b1202c9076e8028412660ebd0f4c8294a147f0a3f01bf87a6207771ac101dd8159412ca1d6506b282a9402ca1d7906bc8240c04960a3f0eca4240e37a20101035c80b240b3f0edd03ab4154e08921ab901274292e14860a4b019280eee1456074a8125c6d841922013106a48092c3a420d8902c481fac040a087d0f9880eec1b420511069081b8400fa1fbd03988154a07cf1ac101e08256c07ce1cc08499c280418c206c28525c280404021ac1045a8257c157a021d0792818e4063a051d022c834043c3a0ced052587a6406fe1c910de88020c3a42010106f88172410920ebd02c4807141de100838e4886f440af21d2100808348410ca05c906388212402f20ebd0ede8020c0b1208910f7881b0a0e971b8101408257c0e9609330672813941dca034f05c287e2414920f9101e8805ac0b3e07008499c6b0405020933024a822543e2a0f15038a82c5438b21f89052483e4407a20d7103c8805ac3ba202d90e9c821ec09021ca100208110414aa00810ea8834e412060f0100c4815d41e420edd055e83f140a861b91012a80c0400860251016b41d2e3582074b0060424ce12660db5002483b74157a0b89045780f4435c908af8e0480f4402aa051500b8810943caa0e4103c8821c41f2208af04aa835043ba2048103ad8149c145e05e48499c6e0417020281049981894144a02250e1282a54084a040b0006829241f220791041281bdc0eb608cd0f58809bc007d09338dc082e0411ee09330d6280b141c8a08db05ba80f5c1f22087100b5877440902075b059481bcc1921093384998145402e20de50f2a81e4410e20f910113822bc0d6e00170f58801fc0eb60a3a8113c2e241dba00a107fa424ce14921b8105c0835c40a46093304fa871d439ca047503c883e4410e206b704cc424ce05020be1049981a14150a0285070481e441f220871011380b8c05ce0609057081e2412620c9100508283c085d09338fc48252c126609b505194283e1c820abc8127c280404021c910de88748402021c01060082124049e0400815bc72a43e520a0900ec8249411520629005483ca418b2095f059280f44056d074b83a5872443a420b2106388017c143e1bbd00d0826841b8a1cc1067e80cc2056f0a0105f087e240eb603730195809bc19221d210f7483624056e1ff102c481fac16320009033d87f54080206690d5c8005400720a2700158283c0aee044103408120411021d9106c88026c144709e107c28154212bf095f0511812ba0e971b61064881d2c018209e303f5836243a420b210125805f4143d09e38060878040cf6010100be83cc4143d0627805c8189c13c5001f80608724437a21d210080831c40fa2033106e28007a07c71b9d01e582b8407c50a23845a8257c04760a2284afc22d402ce030a82a9c280401820d4902a980cc413920429075e82af418c200a10e9a803f20e97074b010040eee14021ac1006083004040a1f310e90836841a420d890e4881d540e6205890db0802d408fa04fd035e8352407761bbc8503c2804140e0c010102878043a420da100808362412421c9103aa824043fe2058900c186d8412be0297050b4257e14021ac10f32835e406fe040504a280012140f0a010d608281c0306095f03dc86de40bc602ff04894038e116a00e2817fc1d4c05fd09138100800040e9702b704c4874840b12074b04244178e192205e30e4886f443a4201010170821243fe2055b8724808040002055b00e2823f43fb1035f8e9a80d7a0d87020100e2803f212bf095f0d6080304052e02c1076e86ef41e420ac103ad86d840fd603f9021481b0c0bf1095f83ad8324213c707d10fbe804041a421bd107be8278a0c6f0b1902344153e0a9e06368357c1df4174106378f488038e3a4a030a84d5c78840ac21d210080870041802084904d5404ce017a1e21009981582103f00c10fc286c94103e033a844fc3684113d07978692835c4134901338e908040438020132826bc292400561de1044082a0409ad00b7806d802dc09af022b026b4040e17c2082307c28278401aa1fe10dbe80c320567028107808062405660ee10fd08040a12c71f8104118120412c502f7817b80184005600810240810240f2e0e0106b08038c3b81030b840480c2a0d571ac10140820d43a921e290e6087a743722) (ReplayFast.packedGroup 6 0x181057f8048a15bf0adf057fc37d43fea07738404826ac15e60772857bc2bdc3892004904c68063411f21f950346823941d2202d3007182bfa15ef0af702f4824d41c52057b8d86879c404561eb10450826c405a6057a857bc2e043ce20e9101698038c101209ab0fe083f043c8201d905c280fd415e60af7054686d14051a09c703c98083a138f077100c08271c112203c306fa8152c3fe90af7857b875c41ea20ae30ffa819ac15ad0ae38daa87fd40a960ae2857bc2bdc1bea07938ffa81dce0a96066b8500819ac01821c0104808748402020fe1065881dca0a971ac102a7814c40a960a7107108348406421cc106b0804ca0a9f0749005e41abe0dca04a1035740a0e3d22028302a74257e02ce1e7104af81e4a10871db50f3880c940e4a09a5038682c943d2202d305474038e3d2208d5007141d3e1a4a1e9104a74167e05020be1057280b940d0a0a850142872143d4a1ce5046282a943a020c850f7e808cc0b3d027b874883e4404f6074f01008030410860aab040d80e7c19220353013780a7c0f12014b0f4c82164000208710f42878040cf60d41021580404103e017d0d928774411da07e50e98812040efa0417015c800e40569027b8100833c40672074f0383809ec1086039f01fd80c94004e02c883a7c22d43a6a09e7067c828540e9e02148013c080401820339001386d8439220a310e908368418e20a7d049c804e40a1a0efd019d8084a004f00c103b081224004e06eb0e48828c437a205790e908368402020d21063886f841a1a084900bc80cc4041a0891042b808040116073900e2818da10af0eb5043a8215a0dd7020101b9832443a4202e9057487d641fc200d9004581bac1121002780138724437a21d2100808172418e20215030382b3a102702350e9282834064a1f8907488130410260587008781ad4168a0217021f828d4151605f70e48828c43a420da102e4831c437c21c31049c8245c10b204bb01e58181c1385010f808783a440d22034701a9872443a4205c906388181c36620abc8303c030406620d490ede40cfe0182045f019f803043922023b0e90831c414fa060701984117e36620489022f40b4e10120567838383b72066707610455c091c36c1083f82608091c074d0437848083cc4086d04738d988120a068f091101a3811ca001f1c010590810de02ce043680a5c09bc0296037281d1c1ca400be09c100e0832441e620207008087804140d08338eb8820cc1f1209e6839bc2f8406ea0736821bc04fc0615056f804a815ba0b3f073705f0426ce39c21ddc818bc0804062e09b2842bc03640dd706fd055e410ae1a82042b0ee840c5e062e0c008503c080411120a068417c08040182082f01978700412021d21008083f8439221e01065886d84192206eb01988222410ae00008227c280435820bb503bc81ee436f21bb902b28059406f21e6502278167c086e03d10135c030406be1f850541831940eae0a3501358194c045609e701d1875c435fa055504e4810fc3b7a000e8135c33e413cd035f806080cc40eae1fd901dbc23c43db9044f85c48167a14f702010d608030438021bf90480874841b42010104908724402421e2103aa8780419621b61064886ef40852033104448352400020a29021083ee415820a7a84f3c279c38921db501da808a43ce204b9030883844089e1b610648814240f1203b705c48107a076f028105f080edc15ca02e501ba86f5439ca08c505528340406be026f013540ede076e0b15077281454084a0e4506f280c9435ca05e501af82c941f22037f01378795412aa083f043887a14115503b781db802543f1a06950dc680d7c03b20f9101a7815ba076f1b8105c080edc182a07cd04fa831d419ba031d05f2810540072035f079483e4406c6037f013782af408ea01f5041a821c43d0a0417019983422076f0b8105f080edc05ba1ea90e7e835d4112a1d190f8a81c54362a097502b380d7e06be02d282b3c6b04050208a9001c83e440ace0d5101b180dfc06e6026f076e82af438b21d2100cc83f1410e20bd90f4280b24082e1b91024080c043ba20f8106a080104108205d282b3c159c02521d910240811041ab2008100a980c32076f0a3501e880edc050e0297016987ca4015207fe814bc25940a3a041f014b818a20fff1ac1014080b4c3faa0015001c8107c06c6037f01b9809bc0ffe0abd062c874843dd202b307e282f64144e05770164811040d021b9102408220406021d9106c88354410a502d381b180dcc04de029f076e874843eb20521049080b4c030600d3014b40a1e043a1d650143872a2076f023506b880edc0fde0a95060e8050a0fdf07ef01f2831340f6e077683f7c1fbc06fe08f683f7c1fbc1f2208b280bfc0e1c040107ef84a58211a070f033901c341ffe358202810fc08208c09020d51004080d8c06e60301055e8748437220fc505ec80b22050f0297020f40d7e074e0a91014880d7a089f1ac10e4886f4400621d21008081444180202e101188172416420a7d00b081ae412220edd055e82e241f8a044f0f768060c0591044f850086b04089e07b90dbc87b743fb105fb82fd815dc088206810240822043f020b99054083644088a022b004d87f843fa20afd0143417ee17c202b3006d87e043e02022b0240822041ab20c1102088026c0bf601028227c6e0435820281014b87304372206bd06ee8113c0ffe07ef00bf833940fda1bed004a81a541dca034f05c28065c07a207910fc087c040902088104508320404560381056587fd20fdf0be101ba86f540fde0e4106e480b7c1261017f8dc082e0402fe05230d6280b141c8a0b7501eb805141f2200390438805ac0a5e0a048291c148c162a0515021286b940bca1de50f2a83e440072083f00b581c8c05b203eb022d4148e07a20d710291820ac3e2a0a668415c20ac152a01428415c23dc1055017f8dc082e040f9a09f50e3a80bf419ba0be506f2811d4082a03d106b881e441f22017f04cc40bae1c9202ea83ffc72a43e520a0900ec822a40c5200a9079481ffc3faa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83281f1c0f8c11b21e090165837a41012032b019740f8e1d2203e307c4812fc05960de901e880b4c171205bf01aa8269c0ca6036f0f748130c09a600c30570811da0b7f072701b787ba40b7e0c59022fc0d4c08be0482825fc3f043c821e91062c87ba41bd203d100db812fc072604d302d3879640312088b04e780d5401220015042387f543de205c307f08744406271d2100808700410ca0c0101708212414020b19018980aac08d103e3850080f8c1f821e410f48831643dd203d100db812fc072604d302d38796403120f0104458273c06aa0809004887144002a08470fea87bc416321d3102e1823cc1fc20a470e9087fc408d20865017080aae10d204490f5080aaa07c702cb06f480f4405a60b89040481c9c06de1ee901f1822ec02fe040303eb87f5408ae05c3019f8297a07c7035504d38194c07c604d283f1c7a44059704c1030fc2a4c17120a9101488187c16420ce10798874841b42010106c4800d40a420fe10490872440dc20d050e7081d543c0202ca8223c08d4109604468199c2804021603b707fc87a82143f1ac100608287c00be01a1019980cc419fa1cc104d0802f2066700c106e2802f20f571f810f8081204110204410450832040f5509af806d80acc04561f810f80812041102044104d74212e14920e91042582024066607e301b7c1c1c0ec2026f01b78724414621d2106d0830043db2023104bc82c8418e20a7d0e18824e4010e0a01010086b0401820401025980cc4140e017f0000808340c92027303e1412ce1b920abc8425c0ffc109501d3825c8074a090700c10e488120c3a420d4902594163e097207290ff88074c0b1d03ff81ff80b4a09071ac10e488120c3a420fc5011882724069502738106809ca07ff0363040480dbc065e03ff045b40e3e01820ec901c781f1c05d508b780bf83e44116e0ac281ffc0ffc0912032301d142b0e07a20ac3010082e04003603530e48828c43a420da10600878c40dca023102e482c8414fa03490ed081984000209c90678804c4058e0e31059b8090c04fd032f81978279a0e6702010060813a411d200e90fb483da4025a076905dc87c941ef21d010f96828b40e661f8902e982e2414921b41026082a4a0ba705d30da08130415260a91030f82c8419c21d2106d083f840e221ce1033f4174e046a03d107c88100c0ba6094b005b822fa0cff0e910448838440cfe1dc08165c3a44040200c10db08324419120761024480b2c040e1b2506a482224029e020b0100807ec00020b1d068e8069410321b1d037780c1a03f70a01010082cb43df20ef90196832943fd20d2d0183839e409f1014f810083a94114a00008183c28040402030700a782cd40dda01dd01e64053e140202010000825a409ea1de90f5087e2407a204bf0eb48062401221ddc8183c280404021d710183800043df20ef9027c40c1e1402020104fe87ee40dda049d0de680c1c080a03c5000283084128a02290ff842a4e1402020105a9871243b6a06f101da808a415260b350376830640e5a1b2d05e68091c36c20c9102448053c03f50a9385008080415260b2d0f7c83be40df21af90196832943fd21d2d06968129439ea1e71070881844114a052d00528075c09ea0edd038142a4e1526068f010080304107e1d710169813a41ed2012d0f1687c940c5a0e2d0e80828b43ce20e11042183e8407a204d7005b420fe107e02010d608030436d20b69076e878840ac209110e90804040a22036505908058400621cc10460806fc19210a93810086b0401820a93039f80c2c00ae1b610648801bc04021ac10060820fc1ed21f25031687404145a1b69011682da41c02072505a28129c0c82048f041a82b040f8202c10490837343a420da10ed082fe405ee03968549c3b7415250b5381008030416a61ec1076080fa400620511048883b74160d0b5381008030416a604db005083c8413d203cd0eb48279c14f6012e826dc136c11560a0101008166c166a06ed060c82f34029e024707488324403f703cd076e878843a4202e101b28042c0921014f80a78131a0b37059b00fd422ae091208aa80fdc07ec05a508ab8748822aa09b70edd02b08040410920e9104c940bee05f6016080dfc07f40921001b863881cc43a420d210e4887cc4038501d7826080cca03a702470db08324403a6014f0060831c40662008500eb83b72016f0201006087da41ed20769005b81c92081f1c8105228103c00fd0b2b8e6083584017908738e3883f843c42054f0298423ae106a00bc8141c0a0c11d60873061a82cac05a61fc107e0805a4396a0f9104c1816ac003601be8595c31641f8202d28439c0b4c10e508eb847587b343dd20791059580804186a02d3026d423ae004208eb0f948076c186a0201016982c9a11d702d3047542bbe0092018d047c87e54037702d3007187f041f821e4102cf806ec15de0b3f0f74831643faa00150e5482bac37020281061a8034415ce04eb05e8809340cb60b8104c583a0419e202df0f2c42cfe167e0c3504bf8003402d21cb504da803341696001b82b8825c400360cf1016f8133212ff097f02ef83134149a0b1b04a6425fe3fca03e502a682c6e01a20ae7027582f44106a0b1b04bf83e24026505df8dc080a040bbe06f705a782e0413160e81067881604167602df810082ad410fe1c65011c8000405be00ee82efc6e043ae2057104b88177c00361e8102c08110409021c81035981a8c1ad10b3f850082cfc3ae2057104b882d0c37020201000d87a0419e2044102408720405861f4d066681d340d470ab5043f83d44047206a2859fc6e0405020b3f0fa681dcc1e990aef85c0823340ee20aef058b82c3c3faa00150f2c82ad410fe01df011c80d5405be05ae8233c119c38010af78dc080a0419ca04e505fa80134194a1f250fc683e340f1a0da50dc682e34071a0af707488038c0ccd0af7857b82b6c0bd209350714826340af50adb8f3882b6a0a9f054f044842b6e1d2202d3007187f041f821e4100ec82e1407ea0adb0e0482bfa15b70adb040482bcc15be) (ReplayFast.packedGroup 6 0x1ed0f768202404f6041e81a1c14843b421d2106d082c840b420422818fc280404021fc107e0879043c12031f077686cd43f720b35037681cb40832001901a1821b41d221e71006fc0f34018200df0590833841e621d2106d0804040a421ce1065882b1a01bf00c100b38037c385208f1005f86cc41ac20331010383ba4024e0872805fc0d84017e00bc806fc6b0401be1cc10231876841b4205a1059540c7e040200c1018f81c7c11ce01f30327877a4033d064f8327813d4033d064f81a1833d4033f0e910f388067c0c9e069b01a181ad41012017700b38203c020200ed0f0082db419d21d6d066a8744419620b4702ab4239e11ce03b7049380dda0c871e7103b940dde14021ac1006083a443ce20377071c825b405da1ced067687bb410b21e9904048190c151a1ef10d78823c4056a0aab03b580cc43dca1b310244872940f120b570600874843c4200bc8321c080401820643044883f840fc2011f0e908368436620c550638829f41272033105278207c00061ebd058f819f4038a0ab500f1834c40d5d06438100803043a621b71027886ad40c8600010001808143e621d2106d0834843c4206e10e7081cc40662033307aa802f206ef020103b987f341402020103b987be41df2096903374249e35da06310f6883a443ce20927010086b0410b204f501bb4249e14021ac1006082f84124e0837071c825b439da0ced0f4c820240db6011f044882a343de21af1047880ad4155602af03b8832241c920a4f0e5286c64127204ed03c4874841b420101060080b8418e205f905b680ab406621ff1028581f2c3dca08bd047683364159604810e4087644034607d9002082aca159708a1011582b2c05e502af81008030417c200030000874843c021f310fac836240a420fe50db2804041a42026103f281cc416e202af0198871441e6a1ab50f72812240d921ff1066c80494093604810450830440f5e009b04f08320413a2088105288154209370a45024d8103a0f5f0be1011581ebc081e1eb506b681204057a0c1101a88278411c209d10e22815420db70201006082f8438521d310db8813c4356a064300008000c040a1f310e90836841a420d890d8c877f40dc21ce106fe81cc43c2a1ea10198804e43f8a1ddd0334817f4024a0091045e82ad43d7a0589015a81ed411da06db001187ad4051a1e3506ac81564090208e10ec882564144506db8e4081204114206db011580604034d0b1f8f6c8315414fa0b1f0289420de04021ac101bbc730416420f3101908748402020d2106c483f843c020e21009f80ddc11221af1041b4249e101207be841bc0804027e0837000040ede14021ac103bc81ee436f21e6501db879c4124e0a430d768276c3a420865017087b7418fa1af10f504276e3eb2052101d0813c413b5031f850086b04171200370040877841f02048104408010439021cd50540836441082031f03bc81ee436f20bb90491831943fb2092701dbc030438e20ed10e908368405c20c710ed080e6c076e0330818fc08040182031f007b82804040200470f7c83be412d21fcd049183a443ce20cf50eb4819be1012050b06c4821243a420101043282c840ac21ea10595870a40cde0a468595c6b0401be0b2a8023c3a443ce2004704048203c020200ed0f0082db419d21f6d0eb6833541eda1d110de8832c40fa6077305a3c2804040200c101b482d1c040200c1011c8719406620001008582224038a0af3058c8171c0a160467009f421fe0402087f0f7882ad4133607b28023c08ac1246080904078040436da1e0105b6833a43ada0cd50e8886f440ac20cb10023833340ee61ccc8023c011c15ea036903a68275c0182089104cd838140179099b81008030406620739019c80cca008f1b81010082e0401820be103b9835a4008e0d6d02668266c0182013b0e5286c94028d01e38f7882ad41122092700f141f6e3a2a1f89052481f8c0fb608268563c042c158d082781e880804018208270fe080fbc1f220697074881e2c14020201020187ee4166a0c19039681064101204130137872443a4204c702d14100e0e660809050086b04080607d702f58212c0ef21bb902b68155401f2036304b3805fc04de0b1903088066c067506978d60803041b7205b9054c80a6439320c990fa083d04137201b90f5c83ae415aa0d15038c83a440d2e06ca81f7c02841e421d3504f4829b43b6a0791044c820b43b8203cd026687f641ad20f91075a80fbc134e036b020180f4c104a0ad905a48110c0a0508278413800b4013e04068413c209c143e0e91049d80efc146a0f910049815540eae022f04fd82a6a01270f910049827ec1536022f042c8106409ea03fe8117c39040145093b874c81c641f8204f707c88028c12750a1f8100803043d820ec103f4871b417d20fc107c883a440d821c910018874840a2205c904888287c0c02036b06a086e143b790a1f87908283a153706b5043683194088d07e3838e86c741a5a0d65071681164062a0e9103f183f04153507e3854d81f8c143e022f00b1829b43b6a043a80b1c058c06fe0dc901e0872440a861d2101c3408be3a6a022e850fc287c0402037f040480d8c39220a310241874841b4204890600808c40b920b2101a48771412721ec904e480e3c000202c7026c41f8e05a60a1f805081362045f022f01bf4069e17c21c8102708120411c20c1100ac827841a6a01a681bdc257c0acd0023801181ebc126a037b04d8421ce14e20c7c806fc29c401be087280e9c3a440e5204b900e98287c0fc609c100e08017c0dde0f31067c8040407a2058f02e540cee39220a310de8874841b420101060080b840942023102e4831c406761da1033080854089d027b85c4809ea06bf02e1063880d7a143f1c910de8800c43a420101028882c8418e207d104888287a070f020101c38080401820c010638829f406760001013980cc2080f062d03994256e12b6016283f1c2854042a07ad0e90804040a220b21063881584375a0a1e81f1c0f8c3ae207e305c082f841bd20e91020380b4c1712)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3750dea87a9439ca04a5046282a943a020d01028081694190a1efd00e787f041f821e410f48808cc0a6501cf80e783a440b3e02d28165c038c0595059f826587494079d02d38504879e405a60b8902cf828dc1ae2095f00b8428de146e1f89039b428de10120a36839bc74540e6e03d100b1803aa099706910549410de020204368223c111c165f0b250fc481bfa018f0809034183a440e0d047382608231a0dff0a0901f182c92079f04c1034f41f6e043a02250e96870943e2a0e9103bdc20243cf2077b01bd8102a0ef70a370e8a87e240d3e02d300cbc6e0405020b89039b81894144a0a950e0e83074389a041d042682074395203d107c882e04104a1dd1032c8150405b21d3902408238411021ca100208228414aa0c110226832043aa20d3901158026c032e018904c880dbc0ef5073784b380a0417c2036f039b81f6c079d00678dc082e040f9a09f50e3a8739417ca0f29003380b4c07a2036f037f428de06f6069f06f281454084a0171072286b94146d0353824a822543e2a0f15038a80d4c06f60b148241c1d8404761b6081a9c74543f12069f0454829241ae202d307c880dbc0332072701e882904153e0a7f06a08716406a6048302398031a0fc706290e5481f8a0c371b8101408339409ca07ed0df6802540d2a078d0dc68186c165e1d15034f8076407a202d305c486dd43f021f0102408220411420c810115879e43f120f9105c080dbc07ea0a4100358132c07020df50740816040ade033f05c24186e0c360b2f81bd83b920c371d15034f80d3a151700a1045a87fd415160b4d05f6879a43cf2039b009b8186c12cf062903f14186e1dea0345049881f6a08170425009b8102a0fc70a090f9481f8a15270235054940e6e0a2a0171072286b9414ed07e3805481c1a10ef087703f14231e046a1d25054941c1e14021ac105a9829dc1c720f25031c825b439da0ced00f680c94116a0813038380e1214ef0a77009bc08d4026e0a92853bc29dc116a0b250383c79e4151602fa853bc79e4146f0a37017d80dec164902fb8447871240092098d00c6823e43f2a05d6851bc75c406f60b250169828da16a71d1505a980bea0d3f0235030f40bee3cf21f89017d8292403ee069e817dc2804358203e3071c83c940c72096d0e76833b403da03850409c204c05f60a768409c2e2410250b538050876d43cf20a8b00fb83ad43cb2013705a9407de046a07da83a9c280435820bb5035281de40f721b790ddc815940ada0965068c875941aca0aa503abc059406f21e650404807fc054a07570545c75c413cd07578f3c87e24109e0757051a80f44151607530114818441c2200f907d2807dc0e0e1c9105188231c1c920c890e908368412f21be101a487684127204d1054480e6c0c360dd48383c1c1c12ce01f70e48828c437a21d2106d080404180202e10250808c40b920c710ed080854165e044e8545c2a2c04560c65045082a04090208810fc081a043bc2002b04e78222c3fb200f907d287bc40e4e05c283a9c259c0ea6056705c480dcc39220a310de8874841b420101060080b84046205c904bc831c437c203490ed0824e4042a04d10135815fc165e08c70724832241d920a83030d82c2a165f0201000082ba405d20b2e82bfc2c640afe035e81b9c0dcc06fe029f0137874843b2a05550fac8148400fe002103d5806dc072609a704e78319401f21d310069407de06fe026f0eca807dc0aa9084f83ed8249203ff02010e8a822d403fe1fc107e0879043d221d9502aa82494109e1e790019816ca03ff00e30f388249403fe0b890e0a809dc006600490fca83e9402fe09de82ebc08040182041b02eb80804358200c10543836e405320c9904dc806e4134a00990f8c822d41f2200bb04a782e2402fe05e68395c2c64139609bf00e142a1e14020201054386cd43f7206ed075283eb4116a0f91039580d0c10da078701238106206871d31069880d0c18410a87854382804358208a30f04820bc1c720f25031c825b405da1ced0676807b43dda0325013d824bc04f2060301d3420be105e08a50211c108c132508a385008228c03f208a500528264c0a5a0f9106c4817e410921d2106d0804043c620b210638876843a22098700b3833d40f0e04f50f208114a114708a30192877941f22072f02b3814dc17120155052980cfc3ca908a38451805dc02ce01ba8447c13ec00660325015283a94114a072504d283e441d2209ff84ff8223c11be01870dce80b4c10120a4104bd81e1c02aa08d7022f87952030f0955016982e241012036e8447c76d4111e0e1101698061c0fbe1de505c4800e410120abb01b7825520a6f056705c480dbc0a6d00338d6080304116a031f06dc816e41e8209b900dc800cc10df0f91043781c641d22094f05c4879c4140203f3074c8202413960c9100e1804c418020205043e826fc05361d2106d0814440012013f06c4801f43f7a040102c482724016a0c61075e411be0d820305023740c7e063e041f04c183a4414021e7100e58295c03f20cf507c882a5c048f023b01374295e14020201052b86cd43f720c19043683e440f0e041903b0809bc048e05ce852bc280435820ac7052b4260e14021ac105da81de40f721bb905bc815b417721e6506bc831941d221e7100ff82e243812080907c88294c13061d9502aa80d4c12b61c910e9083524180204a10e028172418aa0a7d0100805fc08fa000101dd80834090d041f850086b04083e0bb503bc81ee436f21bb905bc815b4177203790ebc835e402e61e7104048259c076601ff05c4828d4141e055501d78046a03ff01ff029840ebe01820c0104bc8315418e20a7d01b9828c41b421be10ed08771412720915054182714066203af05038034c011e067d0e1487af2083f1e7107488107c0397002d03b483de40b0601cb00074107e1402041f00fc81d0c08470d8904248748402020b2102b08108a083f0a0101008107c366a1fb9059a81bb401bd041f820f82b1e05a6095f84048257a083f0a010d60838e41e4a063904b6873b419da) (ReplayFast.packedGroup 6 0x1f890487822940a2a0425054987a44164a04ef840480bea09970ef505a68073c09960d2d0d72813bc03ee084f07c487a44151504cb8447875a40995088f80e7808d403ee088e8265c132c164a1e91030f83e2413fd04cb8277879641f121e91030f40b2e11521e9101654038e116a00e307c48132c11521e9104634132e09961fc107e0879043d221e09062c87ba41e521f290054814941bd21ca903d3810cc133a09b704e58203c1632010104df803b416da0ce90eb6833541eda1d11065882d1c000f06430003410ce039e1fd50219813ec186a1c090068801ec142203930e4081384139a1e7104d58124c101e048104708728402021c11060880384039a0cd50e888026c3fc20a8d036f822440ee207390355802f209f7035505518796208671b0d0115806dc11421e7102408720408120433027d80d5208671b8100e7810ca099704cb0794814941bd207e28071c038c08e605248071c1f6c01c6047306f441f6e39521e9103ed4038e370201cf0071879c41e521f290054822a4158e0a350fe083f043c820c590f7481c2c06aa00d10e04806dc072601af04048203c020200ed0f0082db419d21d6d066a8744419620b470fea828440a1e1b81014082f84039e096e85a3c2d1c3cb1070b80d7813ee0ee61e588239c7a4408e5002f8dc082e04039e02350017813ec0e161fc107e0879043c120a7f059681b14358a0ac502628347412ca1e2d0e4e832741c8a0b75044e822d40446060f041d820241a8a076f00bb8059c101e010100768780416da0ce90eb6833543a220cb101a282d1c064d083b85518073c1075060f80e782e24006e008101ec8120411c21c81018482914175a05590f388202415e609b704e58203c020200ed0db68780416da0ce90eb6833541eda1d1106588183c186a064300254183e06d20d45003d824d40c1e034500a2821fe168e087e8111c70241a8a0aa301a2429fe17020be100e78223c0d3a0a69065a86c741a5a0d65071682a7435ca0259052c822d412f60a7f0e04877d409b20aa38f388190c035d0a7f8dc08073c14fe014104a0800dc010203d907c08120411c200410758816c410820aa30431c073c10c50a7f8dc08073c14fe1dd1032c8120411c204410358820243ce2017700b38088c0a0f0773026c41c2e0ea6070a8017c073c0a3a0459044741d4e16f20bb903a941c2e0e160b2d068e878b4158d070b80e78223c363a0d2d071682b1a0ad71e2d048e82b1a11b71b8105c08745409de0b2d036282b14198a04c5068e825943c5a091d0e4e83274158e028100e787f041f821e410f4882dd4113a0629046d80f440ad6070b014082f84039e002e82b5c0a0417c201cf0068815ac0a0e028100e7813ca09df04ef0274820643fd20d190e8c86fa4158e01cf0fe083f043c821e910f0487164033208a9052480f440dc61d39043d80dac11fe080900208211c362a047b0f34825d41a720a9f00c483f843a2200910189413be039e1e7900fb8213c10271e9104094187e1516061e8427c073c0152084f029281d0436820385027780f8a13ff0de50d7281304039e09ff059242b1e152608b50563802543a32080901a942b1e158e021d0fc681c1a15270a9301bd8186c012a080900e942a4e1026069105498746403a5037b810e87e343a320707840481c1a0c37080904b382a2c0c3501d3854580d4a04770b7903a94259e1402020100e78259c366a0b1d0fdc81bb41a3a0f2d0d8e80474093a1bcd0292808ec116a039b0752408ee039e023b0752835c403a601f6811dc7454039e1e79017d808ec19221b6100e7815c412e205ab022081a041082048104408010439020309020482a043b0a0f810115800dc06f60049047c83eb40686086d00e78120c0912041902a3823ea06f701cf01494259e12ce08b503ed81c1c06f61e71021141c1e039e031d01768147408b21e1d03834259e039e0967010e80c7405da051d022c8787416a6032484b3c073c12ce0a8b059680cb43a5a1cf50452837a407370d710f3c807da12cf07db04b380e6c065a0de50fc4835c400cd039b80e780e6c0ace0b2d0696873d43f12084a82b3c159c3cf21f890524821dc37020b8100e7835c407a201970d6282b14018a03ab00ad80dbc0e4e089d0520805fc132e1e45018b80d12132f01cf04cb8063c028a033f05ba40c5e01821d31058c80c5c093d015b86a28056c00d6011907c880dbc113a00d105208266415c2033705ba8073c01e50337819b80dfa02b7028100e78056a00d7006b01b782272073708a501cd4259e1e520de904b34204e046a080784038130410260a93011980c94054a08a5075281c94026d0a938352806943e4a1f8d05494204e116a04cb035280694194a1f250fc680dea09970a010d608073c0996021d071c83c940c72096d004e87c74063a02ed028e83de408b21e1d0e76833b403da08128265c2804358201cf046381de40f721b790ddc82de40aca056d04b282ee43aca075786b281d5a04671d1501194201e0772080104038132a046704c10119800b43c5a062d07168027c0e6502338500808cc1dda1b35034f802840799023380e781d4c1526021d011942a4e1526069f054880a443b6a07bf0545408ce063a02ed028e811643c3a00c683bfc1dfc046a1e910119829dc0d4a01a5065287c943f1a0f8d06d2813fa046704e9040c87fa41a321d190df48126409fd0a77853b832a40952023304f386b54062a053284f3c279c043a0f2d0e96875940c5a0f1d03488102a13cf0533038e86c741a5a0e2d04f3408ce163a032d02b2804b4063a1d1d076a813fe0d220a8a8299c14cc09fe0b2d068e878b4123a06d504f3413fe37021e81022082104090200410ec883e0409fe0f890119822643b8203cd05008073c0ea60b5300fc8264c0f760a928299c7b54023a1cf505168387413cf069104f3413fe039e04fe8119c0ee41002026d040382a4a14ef01cf021280c94054a0515045283a940e1a0de504d28391435ca07250260829da039f028105f082b9405ca0685054280a14390a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c104a981f02121701cf0485816ac0ae20441073881a041082048104708220400820eb10ec887ea41b220f81001b8141c02f6009b0577813d4144e1de88577c2bbc12aa1e7107c88073c0926016702a742bbe144e1e550f3883e44035e01cf057780c3c0a3e016f0e04826d4050600cc8283c2e0417c2069d0534809a4196a0d2d0d728096414b21e7107c88073c0926016702838041a00af00a90f748254c18b1090b81cd813bc35ca0259052c879c41f2201cf00178242a0ad7071d048e871b412a60be883abc3a441026075702b5830b4085a091d0400838740e82005701cd86f44086e070c82b5c08040ad6072d04b3415ae0ad6000f017683de4158d000f84b381da4145a1b4101cd81c94001e053e84b3c202412cd0757850086b04039e0bb503bc81ee436f21bb905bc815b412ca0bb901dc81d5a0ad70b2d068e815aa13470fc10f20878243b2a0a2702aa4132e13d204ca8513c1a64004209538dce8254c389206f10513809b41c3a081303a0879c4018f039b03864289e144e1f2d05168204c36821e7101cd81c92144f1ac100e78289c013a1f1d017682e743c3a00c704d14289e144e09b9008e8204c0a4a1e7101cd83a92144f01cf051381bfc02ca0753008b4289e3daa01cf0f38838440c2209a5004c87c6407a2039b0513800ac0c7e074f0eb8815dc195204a903b3811041ce206810dcc8120411c208810e5087a3406121f8102048291417321d890ec880cd400d21dd90ecc87ea4376a06ad0540876141b22059901158026c039e0aa9007d801da0dff1e790f388204c0dfe01cf03f98223c088e095684a9c3a443cf20953011a82cbc00c6011904c6808ac02f6098e8031c6b04018201cf0031816e43daa0a99064c80e6c134a0a6b0024823e43f2a06c7039d81e6c0d1500638d608073c00c6009d017683de410021e1d006380c94059e088f002481cea059f01cf0eb8816ac08820681042081204110200410ec8876141f020037016783e44039e03f68167c012411f21f9503cd80b3a00c70a010d608073c00c6077903dc86de40ada0bb901dc805940ea603df01528202403fd0063803181fcc07360725038680e6c014e0049047c81b1c0bca073b0eb881e6c0c65073b80e781cec1f1202fa83cdc073c0f3500fb814082f84039e00fa8031c745400c61eb500248702408360afb05008080409161ef9077c873d412d21fcd067a875a4111e079f06c4874841642016703374122e1f22030f0447824a415460ef48187c073c3ae205ab022082104090200410ec883e041012030f00e78122a00c70201006081b1c00c6028105f08095c083600a70694814a4073a1be50e7a82b1c1f2207f70dc0808041702080905798272c101e0101007686db43c020b6d01b6833a43ada0cd50e88832c40ee6092901b4821c40ff601b7048f8262c007606770f408120407ca0b29050280aa411da0dd903c483a04394a07710244804ec0002087f002d41fee039e07fa83b9c1dcc1de9018b8579818bc0ce1041b80e7828b40836088f00c54095e11f21f95012b81da4145a058307d08018408360fe10e8883e243a420101018f8216a04af02570e7a8057a04af015f00e7814b4014a0f91018f8095a165f0a0101008073c1dda1b350fdc82cd40dda072d0d96826e4023a039b0752805ec165e06c700538063411f21f9504f98175c1f12031e84f9c073c12e205ab02b88110409021c8101848102413e600de8053c073c14d7088f02d58210400820f81001b8073c14d50b2f8e048037e01be086c80bdc26343d6201b10447805ea12a7095304c686c34045608a105408120411021f81020481a043bc20b2f04dc8204c0a490b2f8d6080304039e0b2f0f488204c129e00a68597c1d041a4a1b410492837a4070a1f2905978038c3ae20845026f8073c10120af304d58203c0ce201010e28874440c5e00aa84a9c254c10260741029286d04124a0de9056387a44070a1f29059787454009e015f80d782bba009f00e30eb88013c0ece080904078040401da1e0105b6833a43ada1d11057686f440ac20cb100af80802009f020107c48205c101e010100768780416da0ce90eb68744415da1bd102b0832c402bf04930579819c41ea21c51031780d5406d2015f0e0480344009e0cf10059879640d6608d30570870040436062a8059c073c390204e100598044c090208e101fe8704401c2044a8027c08040002004f03b88322409d60a890daa802f4106a1e2884a9c0804358200c100e7836e40b721ed5054c80a6439320c990fa083d04137201b9075c834541a4a074f04a941bfe3e5206fe818fc073c063e059683bdc6e040502021d0312828940bea0f2d0e96875940c5a0f1d0d6a83a440996077b03ed87f041f821e4100068309416060a630212806bc1f2208090579826ac1396080f00808780416da0cd50e88832c4133e08a104d88120411c21dd10758816c40da608eb0eb881e240ce21ca503178094a133f0b8104cf8284c039e0181047a83ac40d62088d02408238400821c11032c812340da60b4d0eb882a8c099d099f8100803040a121ca503c48267c0ee20001044482ba4066208910db8808e40265099f85c082f840da20e8102c0826541b6204810ee883ac43b1206d30168875c41b3a06710158818bc133d08eb84ca801c411d602b082a7c2bbc07ed0133806081ce41c0a01328317c190c0c5e054e8277c073c09dd03cf8dc080a040d4a0ce50272806940fda0ca50df687c943f1a069501e783b940f4e0af681e7c7454079e02350fc482e04069e03d1038087e043e0204810440822841902022b056380a8a079f01d90f4880f3a099700a1045a876d43fea1b8105c08132c1d8a1cc500628391404760d710341c7e2411b70f91046d408ee047606288265c132c025a062d051681c9407361b41011dc7a44100d04cb80e78132c0aca1d6506b280594054a03df011d4132e039e04cb010e87c74063a04590f0e80c940d06037a8265c2fb4079a04ca81cdc073c073504cb8265875c40efd04cb80e7879e40996) (ReplayFast.packedGroup 5 0xd19004a874643e2a1be9024c81c54092609cb04db8059c101e01010f00833a41eda1d11065883e440a76097b00c9877440cb2048104708110411420081007082b741236011904c88220c0aea000703394220e37020b81014082f840eae0882846dc1d5c092a00950f8a812640e2a0d71046d41d5e0eae0f8d06d28132c1d2203ce83abc6e0417020757060a81f34163a09f50e3a8737418ea0cdd019681594025a031d0e8e83b5417ca04cb05f08073c146a0aaf0eb88201c1ae20de50748879c4158e1fc107e08790408ea01f5015d820241f220a01010080374102e1f5d040783d740202075d007686db419d20cd50e8886d740ac20b5d04e480d743aba0d5d02ae8257402ba1e5d072e8062c09c50807879487a441d2208068557c2abc1d220ac68557c073c3f820fc10f2087a4408ea01f5079483a44155e001306f2879c41375001381408073c002509bb80e783794137601cf03f341d5e0eae1c25054a81dea0eaf1ac1006081d5c1b7205b90f6a82a6405321c99064c87d041e8209b900dc81b54062a0eb9027b828d41d22094f074c8289c0e321e4101cd81c6a129f0fc104a782e240f5600a302ff82a3c0737039b02c542a3e039e09a50547879c41a4a086f047c87e540bde1f19004c8176c00a601310224817cc09420ded0ffe87484020205110e4883ff40ffa046e82edc176c140105ff838d874540bfe079683d5c073c0e3207ab069280e6c134a1c150277816ac3ce20293047c87c641012072a83d5c7494134a1f8901e881a440f560577053781d6c025e1c01014d87484026206a68537c0a04039e0e110308829bc01321f19001c8036c0566022b0fc087c0410460481044086ff41aa20d59004083044082203010fd08040a0aef028105f08073c3ae20577025482ff408820681042081204110200410f468291417321d890ec880cd415020d9107c081d6c01360e1103088026401f61f1883d5c0a0417c201cf03d5838440c2200990f8c826bc0aee04a9022081a04108204810440801043d1a0a4505cc876243b2203350540836441f02022b004d803ee01f60d5107c280c0413c21fa1006a817ea0f57069103d5875c40eb507ab83d5806241132009103ad804bc37f2029b06d086bc4357a09b283adc28040eb61b6106488070c02620c01014d874841b1209210ff881624001209450200802d40009075783ab822d413d204cb0409824741c3a00c703a041d5e0eae1fc107e0879043d221e0904d18254c0ad60e91002b4254e1a3a1b1d000c8254c083100578f3c8015a1347096506b28268a00af1b8105c08015c165a1ac50162813143c5a051d0062818a4113a0b75057980f5c0d050af38722879c415e61d71009f8700412021d210080814841fc20ce9065883e44039e002f01c142bce1f22080900e782bcc092609ab00b38203c0ce201010f00833543a220cb10317815ca00af00570283805ec15de0953022c8725412150aef8e5a87a641215017b8f66821641217039b04854141e1c5a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4410f38812040812080903ab813a410321fe9068c8746437d2049900d781d5c10321fe9068c87464101e01010e888158417020be103ab813a43d520ea9040c87fa41a321d190df481264031606ce8249c124c17120f9100e781d5c092a0895004a87c540e2a003700a0825ec01021de10240822041d621d89054082e0417c206d103ab80b74092a0895004a87c540e2a06dd04d480b4400f61b0d0321815d401a200cb043182afa0c8707570274820643fd20d190e8c86fa4093206430f34401ee0eae04e9040c87fa41a321d190df48126400f61e690551815d2092707570249870240aea1e6903ab813a410321fe9068c8746437d2049905514124e3ce2080900e781d5c09d20819024a87fa4112a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36703ab823e4120e0975056387f041f821e410f04871640332080907c88073c0eae0495044a83464012a1d190f8a812640e2a096b03ab825ca11b707570274820643fd20d190e8c86fa409320e9101658236c158f07570274820643fd20d190df481264158d08db83ab81254112a00950f8a87f041f821e410e2c8066411b60b150249875c40b56) (ReplayFast.packedGroup 0 0x75783ab81d7c11b61c4904c683a440eae04e9040c87fa41a321d190df4812640596)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x200000000900002000040000102000100028402006000020000000002000000, 0x200000000900002000040000102000100024402006000020000000002000000]
private def outputSlots : List Nat := [1337, 939]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 65, 85, 86, 97, 106, 111, 113, 128, 145, 152, 174, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h65, h85, h86, h97, h106, h111, h113, h128, h145, h152, h174, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b12 b32 b42 b43 b48 b53 b55 b56 b64 b72 b76 b87 b96 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 65, 85, 86, 97, 106, 110, 113, 128, 145, 152, 174, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h65, h85, h86, h97, h106, h110, h113, h128, h145, h152, h174, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b12 b32 b42 b43 b48 b53 b55 b56 b64 b72 b76 b87 b96 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
