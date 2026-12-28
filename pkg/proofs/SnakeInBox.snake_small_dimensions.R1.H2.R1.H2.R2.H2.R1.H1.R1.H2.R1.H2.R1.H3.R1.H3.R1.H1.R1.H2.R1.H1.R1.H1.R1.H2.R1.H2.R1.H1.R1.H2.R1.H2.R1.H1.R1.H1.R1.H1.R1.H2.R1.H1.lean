import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(15,true,true),(11,true,true),(11,false,false),(31,true,true),(31,false,true),(59,false,true),(59,true,false),(3,true,false),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(15,true,false),(11,true,true),(11,false,false),(31,true,true),(31,false,true),(59,false,true),(59,true,false),(3,true,false),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(41,true,true),(15,true,false),(11,true,true),(11,false,false),(31,true,true),(31,false,true),(59,false,true),(59,true,false),(3,true,false),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(41,true,false),(15,true,false),(11,true,true),(11,false,false),(31,true,true),(31,false,true),(59,false,true),(59,true,false),(3,true,false),(55,true,true),(44,true,false),(41,false,false),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 110510650499207)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452418818180))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429028706310520840)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 97316511015049)))) (.fork (.fork (leaf 97316510998665) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 1220629) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 99516339626117)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 1237015)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 100615985488007) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 18143619768341) (leaf 48929945346069)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 26) (leaf 154))) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611181998220))) (.fork (leaf 61026049810471) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702859460787) (.fork (leaf 134702322458773) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 35737953443865))) (.fork (leaf 106115288719541) (.fork (leaf 136902151184567) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575969))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 121509793849485) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 114912858317001) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 51132995625029) (leaf 64327135158341))))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 65426781003847))) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 136904298930377)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 123710025212121) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718363235) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 16309330147) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 134705544192197) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 68727329300565) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 139104664461493)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554777) (leaf 136905641238745)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332411)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 17114816731)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))) (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4260103)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227365)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227397) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4342097) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4276583))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4489613) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4407731))) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4473299))) (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4473333)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 1794059) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 11543085091)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 123156845821996)) (.fork (leaf 15771992108) (.fork (leaf 16308863020) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 123157382692916))) (.fork (leaf 15772057652) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 123157516910646)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616)))))) (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 116561923440716))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 97) (leaf 1275109379)) (.fork (leaf 4496334851) (.fork (leaf 4496351235) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108312969388163)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))) (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 44531361898509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 88520417976457)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 15944596496389))) (.fork (leaf 46731190542357) (.fork (leaf 17044108140551) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 10537361555)))))) (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 106113677910161))) (.fork (leaf 106113677893777) (.fork (leaf 124805644050563) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 100617059360903) (leaf 57727112241189)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90673421184014633310388236) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 1433647) (leaf 61027123585067)))))) (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 131403519221927)))) (.fork (.fork (leaf 131403519221903) (.fork (leaf 129968307114531869905174670) (leaf 130572843752768134553338000))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 34638307581975) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 35737953542169) (.fork (leaf 138001260044443) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 35738356146207) (.fork (leaf 96114251522628260181950494) (leaf 4362592317)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 8657575997) (leaf 8657575985))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575585) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 97926681079912863791333380)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 47834058006599) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99740291233317385788735498) (leaf 100344827939109294114947140))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 61029271330891)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491847) (leaf 131406606491791)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639713752531290929283214) (leaf 62127843434573))) (.fork (leaf 62127843434513) (.fork (leaf 51133264076821) (leaf 64327135043605))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 103367511432038939215151126)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 136903762043081) (leaf 68725718491165)))) (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969932960)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 6913024067)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 15235309731) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 131407277777123))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 147497805479605312215908520))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 148707174052606756505026764)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 70926084202577) (leaf 70926084186217))) (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 70926084153425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 2007157)) (.fork (leaf 68727329169461) (.fork (leaf 136905641205941) (leaf 136905775440087)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 136905775554793) (leaf 136905775456473))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8255332459)) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 68727731888189)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 4243717))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4260113)) (.fork (leaf 4309265) (.fork (leaf 4325659) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4292907) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4358453)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4243789)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4276565)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4276567) (leaf 4325725))) (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4211063)) (.fork (leaf 4292989) (.fork (leaf 4292991) (leaf 4424069)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4473223))) (.fork (leaf 4440461) (.fork (leaf 4473237) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 4424101)) (.fork (leaf 4424113) (.fork (leaf 4489649) (leaf 4440501)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4456897) (leaf 4456903))) (.fork (leaf 4506059) (.fork (leaf 4489677) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4489693) (leaf 4440547)) (.fork (leaf 4424165) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4489709) (leaf 4506093))) (.fork (leaf 4456943) (.fork (leaf 4489725) (leaf 4522493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 12080734260) (leaf 1532043)))) (.fork (.fork (leaf 1597579) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (leaf 11544059948) (.fork (leaf 12080930868) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 11543601196)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 11677491246) (leaf 112161863598126))) (.fork (leaf 11677818926) (.fork (leaf 11677884462) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 112162400469046) (leaf 12214689846))) (.fork (leaf 13691740236) (.fork (leaf 13690830915) (leaf 876611))))) (.fork (.fork (.fork (leaf 942147) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 135804653068487) (leaf 140204578889919))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 116560312827956))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x418381a0c0d02060406c00183fea0ff407f5c37e817ea03f41df5837d017d413e803ebc3de81dea06f41af582bd00bd439e819eb813d023d401e83eeb07ba03ba86dd02dd7c06e83aea0d7502ba04bac02e83cea0e740675c34e814ea02741c75831d011d410e800ebc3f681f6a07b41bb582ed00ed43b681b6b816d026d403683d6b075a035a86ad02ad7e02b41cb5065a812d022d600b41f35079a039ae1b340b35019a0e9ac1a680a6a09340135e1e340e35031a051ac0468386a0c340435c1068006a1fd40fd581f506f5417a807abe1dd40dd502ea8275007561ed40ed5036a0d6ae0ad402d50e6a066ac09a811aa00d41f55e0f5407550daa05aac06a83aaa0d540555c12a802aa1e540e5581950695414a804abf87150315408aa0854005587e503e540f28372b82e500e543b281b2b02ca04ca806507a5783a501a543528152b014a0e4a832501257044a004a87c503c5607141b15058a018af8745034540a2a091401158785038540c28142b8085070541828082b040a000a87f903f9781f906f9417c807cb0ef206f281790279700f20f7283b901b961ae40ae501720e72fc19c809ca08e500720fb2c1ec80eca1b640b65c06c83aca0d6405658259005943cc81ccbc0cc834ca0a64026587190319408c810cb801907e941f480f4b0dd205d280e907697c1b480b4a09a401a587a903a940d48354b82a900a943948194b02520452802907c9783c901c943648164b01920e928349014970492009287890389606240a2501120e12ff061202128209400483f8b07e203e286f102f1701e20ee283710171609c401c50f620762f03620d6282b100b161cc40cc502620462e00c41f4507a203a2c3688168a03441d45f06a202a28251402883c8b0722032286910291701220e22831101116084400450fc207c2f03c20dc282e100e161d840d8502c204c2e01841e8507420342c3508150a02841c85f832101214110a00841f0583c101c143608160b80c1074141a080a0b048200828781038178181028140408380b060202028201000170ffc07fc81fe06fe60bf803f90efc06fcf817e027e403f21ef80ef981be06be415f005f3873e033e409f011f3007c0fbc83de01de786de02de406f03af306bc02bc825e005e70f3c073c819e069e60a7802790e3c063cfe04780879003c87ee03ee607b81bb905dc01dce1db80db902dc04dcc03703d720eb806b9e1ab80ab9015c0e5cc1970097208b800b9c3e701e7207381b3982ce00ce43a701a73e05380939009c878e038e606381a39051c011ce1c380c39021c041cc00703fb20fd807d9e1bd80bd901ec0eecc1bb00bb209d801d9c3db01db206d81ad982b600b6439b019b3f026c046c803643eb01eb303ac0dac82d600d670eac06ac81560256601581e59072c032cf0d2c052c8096071660c580459042c002ce1f980f9903cc0dccc173007321d980d99f02cc04cc806607a660e9806990d4c054ce02981c99064c024cc113001321f180f19e07181b19058c018cc3a301a3205180919c02303c320e18061982860086438301833fe04180819000c87fa03fa607e81be905f401f4e1de80de902f404f4c03d03dd20ee806e9e1ae80ae901740e74c19d009d208e800e9c3ed01ed207681b6982da00da43ad01ad3e0568096900b4879a039a606681a6905340134e1c680c6902340434c00d03f520fa807a9e1ba80ba901d40ed4c1b500b5209a801a9c3d501d5206a81aa982aa00aa439501953f02540454802a43e501e5303940d9482ca00ca70e940694814a024a601281e2907140314f05140114870a030a60428082900140fe4e0fc807c90de405e4c07903b920dc805c9f04e400e487b241d900d930d64056480b207327066402648232003261f480f4903a40da4f05a401a48752035260548094900a40f24e0e4806490d240524c049038920c480449fc109000921f8907c403c4c3710171203881d89c1b100b120988018987a203a240d103513c151005121c880c8981220222401103e1383c201c243610161301840e84834201427c121002121e0907040304c141004121c080c09c0810101200081ff183fc01fc437e017e3c07e03be20df005f1827c007c43de01de381bc06bc415e005e30e780678813c023c7e00f01f7107b881dc06dc60b7003710eb806b8e0570097100b80f38c1ce00ce21a700a71e02701c7106380238c10e000e21fb00fb1c0f6037620bb003b1876c036c40b601363e01b01eb107580358c3560156202b01cb1c1960096208b000b187cc03cc40e603663c166006621d300d31814c024c402603c63838c018c4146004630e180618810c020c7f800c07f441fa207d01bd182f400f443ba01ba381740274403a03da30768036886b402b4780b40734419a009a30468006887d403d4703a80da882d400d461d500d5102a804a8f8054079441ca206501a5182940094438a018a381140214400a03f2307c803c886e402e4780e4076441b200b2304c800c887a403a4703480d4882a400a461c900c9102480448fc01203e220f1103880d88c162006221d100d11c0a20122201101e1183840184414200423c3820182204100811800407f841fc00fc386f802f8407c03bc306f002f0827800787c3dc01dc206e01ae182b800b8439c019c381380238401c03ec307b003b086d802d8780d8075841ac00ac304b000b087980398703300d308298009861c600c6102300430fe00601fa107d081e806e860ba003a10ed006d0e05a009a100d00f50c1d400d421aa00aa1e02a01ca106500250c114001421f200f21c0e4036420b2003218748034840a401243e01201e21071081880288602201c2106100210e082000210fe007e0c0f8037820bc003c1e1dc00dc102e004e0c03803d820ec006c1c3580158202c01cc183300130411800183f0fa007a081d043680168301a00ea083500150704a000a087900390606401a4105200120f0e20062081100210600401f8107c003c0e1b800b8101c00ec0c1b000b0209800181f0f40074081a006a060a8002810e400640e0480088100400f80c1e000e021b000b01e03001d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31c984d982ecc10660f33073583eac7e913ac986e18264a5593082b0499835cc50813cc98ffa83d7a59930af305198202a49930a1906718a14419e530c9840d8231a419308bd068e4fd2678920b8297a4c398c404209ed040d8291c6f820deb06e18389c18253549863682bb24a930deb06fd4e5261a4e0c1304a38d9c242930b7104bc4f92613e20e630544825241cda09d1060982cb413213c4985318334c588134498735835ac1066093306798b04419520e1897c4c3c8c1ea537898699829ca4f133d4113484ee263f9a358895c4c2654130133898544839442fa13d899c7882e6a5b130a91065a4d6265a020dd5040d8381a53130cfb077d827ec1bd60a1b048d8256c17360b4718804ca2611fa0b829144cdb841dd93c8987318318c10c60c9304a98304a5113091b06634c2266fe20ec09044c300413e209eb04ad89c261d820f1105444ac2613d20955067048c2617860afd04c94b42618020e63053682bb416920b35059685f6c18260a1b0743835d412ea0e530470823e2781309f105ad82f6c72c20a889c04c398c10920aed06228d9827fe308ad06094bfc612660c0a9bf8c27c413d61feb06f58206c1d363c009ef8c2cb418252df18400837b414c60a0b0be58347468820fbd12e882d626de30ded0531836f4177a0e829978ce0c4130122f196b082e0a79e30ec104f5837ac1e360de09c78c286c1a8d28f18fff82eac1f560933079982e2c16962b709db8c3cb453c12b71866a827d266e30c0107138349c1bd6081b074d87fac3fa23171864883b0242e309ed17a08304a5ce3086d05444d9c618da0eec9338c27c41cc60cc5056282a24182608db048d83c9a48e30deb07134e1c614c60bf30735834647f630f7d06714bec612662c109bd8c36641d063bb193808202a57630933077983862476309eb0ff5837ac10360a4706938d20253630a5506ea4c6c63ffe0c0d040683cfa5d631fff0ff3834341e2d3ab1974082bb25563083319e84cac619ea097d1e58c3b546ac20b829a58c396412b20e0307c84a2c663420cd49858c298c1406344110608338a6e630a0b0be58d10416b12b3187788298c180a0e0504ac4b4c618022021040d87fac1d820c910fe883a6c17360deb050d8389c1a8e2fc09918c5f443fa2095110c84b0c614a20ec09a18c7fac1d8124318419833ca70630da9070c4a0c6144a0e989818c37b41a3a344107ca83a0c6ac20cd49de8c28cc15e60e1899e8c33cc1c3123d185ce838627ba3080104d082e841cb125d187508256273a3084904cd85fac15b521d18fff8232c13960d2d074649b4613e21fd1074d8266c1bd617eb04ad83c1c15120f2d075a4a346180209f112a8837ac1d361fd10be88324412a20a51054483b0416b63551840d87faa4aa3215104f84e54610960f3306f98386242a3095b04ed82a2414da095105a44e9461e5a08489528c20941192269104b9828cc1d660e0b07c88880250a3083307354c1461bda0a6306de82ef4192e1ff707418ae46135633918419839cc4d213d91874d8266c1bd617eb071d83cec65813191853a832d243230a9105444fa4610660a0a9748c380c11ea0d829348c3bc4159208c905044ca4614060ce29148c2fb476820d031ef04d24617da0d5d05ae8264a51230bed06b289c4416060b75051e837624e230c0105f68398c153a211106098c044108a0f15078c83b0416c20cd89088c30041e060b7507a983d84119a0d549508c21a41f520a449108c3bf41f5208589608c20041c660ef31c08cc904130128118574823e260230e63059682a4c1d692fe1868e8df86106617ca93f0c20041c660c7304c0821c415e13de1841e83d4a5bc30e63064189d024bc309fd04c94e7861de60a1894f0c2e6c7f420a1b05968bb861a8e09ec9b70c27b4165a36609d70c31842fa12ae187318256c11b60deb048d833ec148e0f2706b2827b41dda0b2d1e904bd8613e20d49169083594165a09fb04f68246c168d2d61856a8d5861756093305c54e58614da0b4894b0c347412fa0b8290b0c3bcc12660baa9730cec041511366186368304a4cc309f1073182d6c15f6094706938808415120eed06a4839b41aca206187498304a7f4309f1073183a6c17360deb050d8256c1c4e0d4705448304c1cda0eec9cd0c2b5453430a1918d0c212c1e660df29f50c271418252ea1860082fb415ca09e5046f83cb413da30c1065a4b28613e20e631710827b41dda0b2d169082a2412b608db06f58246c19f60f2706b28f48616a60c129690c27c41cc60e6d06a48304c1aca0e2706f5833ea5c43262104f84d8861cda0c129310c291c1a8e0b4706f58286c1236095b05cd827ec15120bd10724835924043094706938bf06500209ec9be0c2fb4118e0c27054e83e8c1bba0c629ee0c2b64167635c186f5832ea4b8309f106cd82d6c68020bd090e0c2ee414f60e7b06f58206c1c7608bb1960c2264173122c1840083bc42fc21fe107a84930614c63f01162082e0a618322410783483061056093306b54bd061c4e0deb052349d0611260dfc9da0c31b41a060b7499a0c20cc46830cf3050c4f5061bda0a6307398fe0410660dbd05de8c80242830bed062e8257418c5364187a2825624c830ecd073f4e90614b20c189520c32641a31324184b482862448317eb07234f10613d60ec09620c2b4c19c5344186f68298c177a3e809420c3bc41d920cc905044fe061bda0a630739835cc16e60833049983ccc1356082b07b58fc0419c60ad318408360c7d030803068e4ba0614da0a889b40c2eb41dd926818776827b455030a6d079682a22450309f106e482f2415113481940083bb249030ef105318202419c530818569839f417053f0186698280c1b05370184198332a4e030a3306d54ec061bd6095a9580c347466030981051583ccc16652d0186938a0044a030d9b05ad8251c62031fd10be8827c41dda09ed04a482e2415112a0186f5827aa640309ab04c1488062fb20e589e00c2d6c2fa2340184a882a2248030a89042883b0250030e6304e982f4c1825) (ReplayFast.packedGroup 6 0xf4a9df2c20041bda09a907548ac027bcb0e6305a98354c16e925e58531838cc694a09330601881927dcb0a1b04834bb9613860ebd063149b9611b208989d72cba9417052ae587318256c11b60deb048d8291c1e4e0eed04f6831b440c120e5864a837527ecb2161050c4bd96115a1ff5101049d9610020ed507e08386266cb0bed04f58386c1bd6091b07e38331c50d2086298b2c34345a01216586138e994157a08629b32c3434103625009d32c2fb4118e0c27054e8218c14ba0fa29a32c29541d81246585318344c1c26098c9832ca9a415e1206586b58338a7f4b080106f68bc94694a0d83076a82b54135609950419826042f960a15068e4a6965e0a09ec98d2c298c1c260d1305c64ba965a4a0d829b52c7f4c1c6608330499826ac6b320b829e52c30345e0a0eec9a52c7f4c514a0e329c52c308c13b928a58419824cc13560d6b11924bc9613160b8b0419824cc1cd60bab1192cf1241b053d259c0482a225a4b0ded076a8bf2415a93925868e85ff419c53125868e85ff41b053e2586f68298c18061ffd06718c2041a393225850c8b214784b0f69068e4b09617da37c507314909617da0e63063183e8c1bba0d4304a982a8a6f8b094306a183e8a778b0fa30431829741f8523c587318348c1ca60be906ec49716418a0ce29ce2c27c41d12310498e2c398c7f0a3ea111a24bb1613e20e63074d82e6c1bd60a1b04ad8389c1df62479054449316180217d1156c8b0c2618b3df105764831616fa0b829fa2c398c17363fa1050d83a4c5dc12b4584f58256c4801234594dc835946c520efb06288286c5609294585238a80463092145871383c9c1bd6091b074d8291c11b631009922c398c118a0f231a3c4b116106609330be582eac17060d8304be8b6627f0b0e27069383c9c1bd6081b048d83a6c3fd608db1b1c4b61610020ef10ff08204416b129858454833f2630b0a4706a3837ac1436095b05cd8d8e2750b0c6d0781835d2650b0d9b129c82a443fa12c8584d483862690b0d69068e4921614c60a0b07358338c14060f4505ac4bc161a8e3305050d82944560b0b9b0be84cc16148e0d4706f58286c173617d10fe8825444111310586c48b0e43fa13e05860083244152230889302c308c19c53a0586f6839ac1ad608330499826ac10562e2907414e0161bda0a630671839ac12d60d6b05b5820cc146609330699826ac1c160a6b041585fcc124625c9056e83d7412b22a4107414dbe613e20e27069383c9c1bd6081b048d83a6c3fd608db0be8890e4680130f98fff838d41a593f798741826d41205377995d882eaa4ef308e706fc83d9a56f30fb504814cde61072081891bcc31c414f13d7987318389c154e2eb892bcccb6410da23b094bcc94046aa22db890bcc37ac4aa13e798419828cc64f2088b064282cc4117132798778839cc1916205905044d1e666720d64923cc304c1b8a0d64943cc27c455c20a8907628bd8463b137b9860085f443fa20c5118b84cee617063bb1074c4f6e614a2317096dcc30042fa22ad9062883b0253730ec50728835946db217d0975cc3d4c182536b984ad8236c1bd6091b052383c9c7973228907314b2e614c63f59040c833cc15e6083305198282c1cd6080b1e1c8338c1d0a3d98999cc21141825233984d582e0a7a730d271ff8880826a730f8906b2494e613e20d9b05ad8ce226273098506b2484e618020b6104b0837626c730c0104f885f443fa20c51072889c2278730a031b204b0e6173638f104f6490e618020c0d0be887f4414a20f1107604bf66135637d98419839cc50813bd98671883041a3933d98735820cc1316242896ecc2604172a0ad492ecc5f4413b235c1074d4c7661dda0d6505a38246c13f536d9877d8286c17353ad9852483bb255b308910fe84cb6613e20e630ff588ec410360fad05ad8349c40423ff105444fd661cae093907874dd66134e093904b34ed6610020ef10518838c43fee0e0f1aacc906410f12559866b824e4125d295986f68dca41c3231c906c1828641b3a0cdd068e4a966180e0e070483837ac10360a1b07a38389c128e0a271e34481661f620d45043c4be661ce60d730419824cc19e6082b1b94838627b330f7d074c4b6663ffa0d1c9accc35ac789125998fe9838cc16660833049983ccc13560d6b05158f12452c12a99867d82bec13f60deb040d8246c1e8e0e27061382d1c78d1209985de8260a7e330bed070d8a46412360ebd055e8331c15392319855483a627a330a3305454b466765227a89a8cc39a448320c71043c4a46613d61feb11d8837ac10360fc706938f22440412a199e0c8355c14720b569e0cc38e412720e2e9a0cc27341cfd2419864582a2c10660a33067987f2c6e520a189bf4c20044fd339e904c04efa61432243119f4c342c19160d39043c4b7a6146609731348497a653d23f689cf4caca41c6529e9840083bc411020c810ff082044192e0d9704d38239c6e520e390fe58359c14660e6904a28382c1cb120e997d4820027ed30801077887f84102209a70473838e41ace0e6904a28d5a6143222011cb4cfa4419e52969855f822fc5cd1216987d98df846b512e6985d7889a44cd33b291b944e9a6174209809534cde2413e5326984518a04244d32b2916084f1a617da1fcd04f683bb479122869855e83af415392069866a8fea66722098a97d4c7f4c5be2098093d4c9a441ce60d730419824cc19e60e331f544d6a61f660a730419834cc3fa609f31f54c28645d53080106f6835a4648232f1068e4caa610020a630fff821c411e20981060a83354189a0e8d06c68244c1a59372986f682cf441913b2984158aca612660d73134848ca614c617cb0415820cc126609ab06b58fc047f6224c09f14c32a413012e2986ce834726c530d65067d83bec1bd60a1b104482e6c3fa12c2999c8833ca68530b9504c0490a610020ed5056a8cf24182a0b9519804bf26133a08dd068e49f26182a09809de4cab244b912bc985fa824fa67930ded076a82b54102a35c986ca834724b930ded079e834f41a39)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdd14d04980e1bda09ab16be8bf8264070bf90bfc825ba7807080107788298c14620e310498820241c1e0d01197e85f2c3f96082b1194820cc146609330679826ac11e60a8b06b58286417060d831bbe83df419d2248105c98d87265fb0ded068e8ddf413560bab0419824cc19960ef3050c82b741dba0b4c9bbec37b414c60b8306c183df419ba17fd12644b5f6100209ab05d5820cc12661fd30779828641c3208e91f14499f610020ded0be587f2c14560833051983ccc19e60e4b0455826ac1a960eab0599828641c320b8306c1833744b7a09810654886f419f925bd840083a841742096915bc486f610020fc105e0824d26d7b0ef31c188b042757b08010be5828ac10660f3306798262c16660a19056a89d9474d120bd86f68d1041a3a0d8306b48fd92767b0ded1a20834741b060d9516b04b4f613e20c0d129ec3bb418da0a6d102e82a22427b081b04a38349c7971363d84eb834341ebd3a3d902e8206c3fd6087b05bd8381c118e0c27101e8eb745f5a0dd6901ec300417da0ae507728275c77120f5e95eec97741aca23dd84f88398c188a0f8910b8497761cc60cfb04fd837ac12360e2705a38304c115a09ec9d6ec300417da0e631ce2885144cba0c1304568311413da0a4707238351c1bd617eb050d82b6c194e0b9b04248a0542fa2208917a482a7412c209e9079c8228c1ef12e5d846a8df641315265d87318a624428a0c1304568311413da0d6505238c6141bd608fb05e2481767a720e629fcec39cc1ae608330499833cc1c66082b10ce48e7613e20b5b075d82a241d8a0e5104ec4a6761c362889054e486761bda0a191e1282004143238311bea4aa761ce63f1d0419825f446712c9d86be82e0c155237789c4ec30346df1289d8614828a41031209d85fa8dae27e3b0ded0739835cc1066093304d5820ac6249231d8462835927a3b0801077882a041d020c310518824c41be233ed170ec273415ed361d85a2831e24c3b0deb07e34e8761bda08b905ce832e2443b0c9904ac4f076683a0b25120e4d0761c4a0af0920ec3ecc18e60a730419824cc1a6617cb05d583e2c75c93bed84f88c6b41cc533ed84fc88fb66bda0af69ef6c39541d812ded95ca8318a6bdb266d1b76497b614c61fff04a6839341f260dac9f76c2a74162a0ec09b76c37b415e20fb30439831cc14e608330519824cc1a6617cb07358232c13960cab063582eac13e60d1d1e24828641c320cdd07418360c48ca30f9074682634146a298507614b9b61dda0f2d1738499b61bda226d07ce8c1941c31226d8578837b410e60a730519834cc119609f311e8836327f5b081b17d6c231c184e285493d6c27c41cc60f470463837ac10360a4705ad8349c40420eed18d6c3cb4165a362105444bab615520d7d042e49ab610020ef1059282094144a0ac904648af547c5a0c310518824c45e5a09b69f96cae5417a92f2d86f68ed6415e20f6907d9821cc14e608330519834cc2f9608cb04f983474432a0e189f16c20041de20ded1eba82f842fc20811060482e9c18ce0be7054b82e5c1c0209a70473831c44bd2290d16a682bc41f6608730639829cc10660a330499834cc1a160c8b07358232c175609f307c58e3d41c320e6907b48359c1a3a09a906ce83e74173a0f67069c82e0c1b1a17f9063c83dd4109a2e8d1eea833543fcd2d4d86f68298c1a620cb11df483d9c1cd20f6906b383474791a083306858322c15560e6b069c831e414460ce30bfc839f45d1a3b8d07ba8bac4102a3cb09dc6cf7543fce08151e58823d412060e8306d5828cc101624f504b38261466192e8d9f2a87f9c102a3cb1195883dd462aa0c169e46c37b419e609ab070c83674155217f905c18259c1eea0985198687f9c7baa3e549986c33d4182e0e91143c835441e5a39d105e84a4361bda0a630be587f2c10560c2b0419828cc12660d3307d983dcc19e61ff304d582a2c1d560d7306b582c2c15e20a19070c832c41cd20f6907b3834e41ace17f9063c8288c19c60a13127a82ea412ce308106ce826141eea0e8318e28240c7baa08f5114a493d61efa09989c7ac37b467d2237907118ce541a3a088b04d4828cc15e6337899bac2a74162a34649ebac3bc414c637b5050282d8c19de0c710400837b4446a3559073483da416d20d1d13ea826043fa60c330419828cc19e609ab0755838641b3a3f789bdac20041de20ded189a87fbc183e098f046b836dc19ce09ef05048eca44f520e7304b9835cc5f320aaf0419828cc12660e3906798262c1e9608ab04d5821ac11e60e33050c8e754130227e1047482e8419620d1d04b783e742ff20cd514ea89552626b08010778831c4141239e90739820cc1f660cf3101a488d6100217cb0515820cc1e660fb3067982ccc406b0af1050c822c46fab0b6904c049f56116230651c184af5614c608e3182848f56572236f09eeac30047e3235d58570893524bab0a191ceac22c471a929d58400830041bda0ca1047482e841a3a0d9d07ce82e0c19aa0f7506f78fc6449ab0ee107604e35610020ded050083aa470620fc10654833a419ba0e8306c18c6941d860cfd071a82e324aab3e5506f74e556130208e9068e4c556428a29451e5c4f9561cc60d0d18b288514528a081b1e52831b413da0bc706138909419260c12942ac2fb4572a21651fcac318c17aa17d5041e82d7415392b95943482fb2672b0ded05318388c14460d1d0671826a419860a85055c48656173a0f9d06c64ba5617da0e63045183c8c153a09c3060948a561de20b1f05bb87f9c14112495861b8395c6e51289596ec82002612b0cb907858222c10660a330fe985f2c15e62314998ac3dbc462b0ded1e0a8b456143208e9070c826a41a39291585ae8397418c521159de282fb27c2b0e5d064a4b85610aa0ccc9b0ac3c641db126158406820da742b0ecd043f4a8561d9a0e16990ac96641bd9221587668327a782b080104c083aa41c31241585bb83b3415ed281584e188504132520158bee83de27fcb0dc305dc4bf96181a0dd69bf2c332c1066) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xded0fe982ccc10660f330679828ac6449271b846d8dae412360f27140048c6e2f960ef31f544b46e13e20e6305ad8251c4502082d0616823b27c370d5112ec4b86e180217d505ea8345468c92a1b873a826441a420dd49e0dcfccc3ffe20bd130185f2c3f96082b06c1820cc14660933070183b2c17960a4b06d6834b43faa267c9af5cfdac4f5a2b949cf5c8ca468923c49164e882f27dd717d11775c35841d8136eb85d68b8524dd70dbd104c4ebae128e0d2714008f2e245d70d2716b54f3ae18020bed05ea85f5414aa0c55048a8a6741d813f6b94358e6ac50020e270693837ac10360c0704638eaaa5ad7280113954d5ae13d61feb06f58206c148e0b5b13404f9ae55020eec9735c321c150e0deb0bf58291c124e3cb89135c84f470d53c6b84f882d6c128e2e6d04f64e1ae1c0e2fac9435c28344f5a272b1cd58206c1c0e3aaa93d5c398c1ba60ed306094ceae1d6a35ab0583891c4500135ab84f68c3041d6939ab8ff588ec410360b5b06938efb4404136ab95ca8eaaa4d57339107a54eaae18020bed0bea82f54122a0d151ef682a72495709f10ff588ec410360a6d05ad8d4ac5eca0a889395c2d6c128e0d2710918808246570c0d14d24f4ae54b2312a9695cd7541801352b9ca48398a4a57205d13304e4ae54b23dd51895cbeb410363e2b85ad8f42a5c572c25049b8d994184d3a2b86868bc4a54570801144e837b24457080106f68e72c1eca08e506728287c1daa098b04198332c1cd63c49041c8298c45e22f2505be8338c10a60b9305264e72e10020ded19a5830a414522cca9765c5fe417f20a8f0747820e4183222cb86798f9e415e52ccb841c830641be60f33042583b5417ca0b4e9fa5c27ac3fd60deb040d8291c16b62d3c99a5c20e41de2354b04048f4726a97080105928bc2c6e163a4b1ab98a9cc1daa0ad50ff28d0a2749708010778837b414c60c05070282d8c4d160ed5056a87f944316083304d582e0c1b062d25046e87f2c14560a3307998382c1d560b3304818f7441301218b8400837b43fa617cb148549a2e1bda098b05c58212c10660933079985f2c17560df3068e8360c19ba09f9050c4bc2e2fca32b09b85c37b476e6098b162282e2a66170fc707d148c2e48e20e9a9e85c251c5a792d0b84f88398c120a0d0506b24a42e1a3a0f9504c04842e50820e7306b9820cc1266098b04d5820ac75c9220b930e825ea7817080106f682be47de620f30419833cc13560d83174887ff41a3a1fcb0515828cc1e6608f3059983b5415aa099504c0833a41f820c189f79c93cc4bca0e7d1b5249bce13160b8b1792820cc126617cb073582eac7c4924f3840083b5415aa0a1515c4483ce1bda094b0be58e2cc1a39277393318e5ca76e7080106f683b5415aa17e50ff28deca6ae736a505be885ca72e70ded18318eaf41a3921738531838cc642a34a5049985ff440c92a7386f68298c13160b8b1792820cc126617cb073582eac1706097d05be8e4926f670995074a8ac0277670801077887ffc1e020881064082f842fc21fe104088304418120ba7063383b9c17ce0d17078b82a5c172e0e01041c882ca69670e9106a882f4271671ffd074a821d2616709cd1356482ce13f237329f99c35f4155233b89b99c37b475a608d31e24839ac1ad608330499826cc19e6098b0725820ac45820a19070c8269c1e520fc91be9834741ad20edd07b48359c11ce0e3905fc830345fa63c430ff34bf4e3f9a2f129be9c37b415520d9d07ce826a412ce3759069a83d9c182e09850bfc824341d222be3056687f341daa1fe69d69cb98c3fce3b1311608269c1f922eb11aa98b27412ce37590fe685f4c45c60b8305d5824cc1de60e1904d483d9c2ff22f129aa9c37b414c626130be98be4c19e60ef31109820cc126609670be5839ac17561fcd068e882f417060d830bfe8359c19c6201314894be4e18020ded050c8386414d21fcd1789822942ff20bf907b38239c11520e6907b48259c1ace0d1d0be5820cc13560d8305fe835441bb20cbb055d837ac2fd60e9b05f58d75452f12f139eea8a9647f5a25009d89c26cc1b660bb30419824cc1e6617cb077983eac52b1291386a882df4182e0e911e5c8f62417a126139bac838e41ace2329105e4884e1bda0cf30779820cc126617cb05d58ddf41a39201386008349c7f0a081b077082b8468612be3965083cb413da0a4707238351c168e0deb0bf58286c12360e3b079d82e6c13f60b9905e889b941ac922e386f6839f41b3a097d070c8305c19e60ef30506820cc1266248506d98359c45820a3904d383f241d220d5105e885f4c173629e1050d83cb45dc12e6394318a8544cc70ded163182e0c79620bab07ce8aec258c70ded04ce8367472a20ed49431cc08c5b45306386f68de8c11ba0cdd1cd04de8e1bda0d83179282eac15aa0933076e8e7825b470ded1c518aa8c1b062f2505d5824cc1de60a19076e82b5475470bcd070b4aa8e1bda08dd066e828641be60f3304258f10a71470ded068e85f2c18560833069983ecc1ee60cf3078583a2c131608ab04d582c2c14320e1905c18f88c175121239df683bb27c472a15076a8a88c19fa0be5070b4a88e14c60b13070982df41c2a0cb1065c8d0741f720b389811c37b414c623c314a182e0c1b06377d07be8214c77b123c3840083bc41bda0a63162183c0418120d9704808a50c17060d831bbe83df461620d1d0be587f2c10560c2b0419828cc12660d330679823cc15160d6b0585828641c320ce30674822a417260c53069c831c418f1294386f6826ac17560833049985f2c1de60b8b068e828641dba3c43950a82b5258870ded05318f00c6a060c43052183d8c3fda0d631f81828641c320ca91b41820045d060d8313f4820041742388304198262c4c820ad49741caa0c100136838400823f417062a8384d5820cc3fa60ccb04c08368417420b4c9c41c312c12960aab0fea896f27e070cf306f9820cc1e661fd30425899041daa2895060a839fa6a070ded130182e0c1b060dcd1d5e834745a4a) (ReplayFast.packedGroup 6 0x3c3a98c7c2004630e09809f47c8c5c6e1e208f18dd8a23a751f0e3b065d8d26a651f0cfb077d837ac14360e3b065d82e6c640d288f875f83d7c461d208f856f83bdc12fe210e9b87c38e4561e226907d74ac3e73d23c3b14b448c3e421e0f7718dd83bda6a1f370107d94943e1c760cbb1b0a4a43e69220afd075a4843e6c1e094f18dd83d3a6c1f08010600827c41cc6277718438e7a413020ca11abb895dc44d20baf06a8823144dee36f7061082f441d360b9b06f58286c12b60d0706438389c1df60d47041a8ea147eee0d649b7bcf3c4180126f784f88398c5e0a389d0be888d141d360deb04ad8341c190e08351d428fdde18260c4507498eac24eef0801061a8badc73d2098106508e5dc6aef0bf912bbcb26c1bdd397798bb889a4175d317786a88b26c1bde08c5193b8cc1470f60c9116cb4c9de1802247716cb83244760e0ec0923bce96c713a3e0519428ec5c1d36099b05cd8206c1bd617eb050d8396c100e08c7071d832ec190e0aa7056d83c1c1df636b6975bcf76c75ad36b7976b82dc414da2890955bc2264656f0c0105f68398c1b020c911deb8f8dc1aca2ed7122b82dc412a20a6d057682cb418260f23114882a741e2a2a11110882284148a0eb9109bc37a41af13e378600827c417da0e63066282b1415120b71060983cb470120eb1079083ce44da20893057e82a741146201505d14ef5e13e20f71176b83c9453ae0a891762829b4165a0aec94ebc27c41c120f2d1aa482f125daf0d65122b895424daf0e3d054e4eb5e65ae0bf91c134cb5e13e22c9b05f7889a41f5e0d5104628de5c74b62f051c4e8ca14468a0e9b04cd82e6c10360deb0bf58286c3fd6080704638256c1c760cbb064382a9c15b60f07077d8c15c19222457146882a2414922890922bc27c41e5a09891c044c15e10020c010760832844fd1379786008b65c1922387b1d8383b04194237e896cbc30041cc60bd1074d8266c17360deb0bf58286c13d6095b071383c1c1df60d4706b28fc5c12423011060983c0c1e460c6d1ebc4fc5e18020ec106308b01a4e2f08e9050c4ec5e3fd6081b19428a5a2462f318713634f45e722e3e47170b4d45e19b235c118f34e45e164a3a47048b4c45e1cca2801118582f425c2f3a1705928e91c14fd3a17860082fb479ce0ee504f2835dc1a3e0e3f0be987f34602f2d1906d7838e41aa22c9b04f782fe4118a09f118f3837ac12b60c871d42825d457ba2e8098f3c27c41d360cfb052382f441aca09ed077682e2455ca2e809e73c27c47cce0b090587833dc2fa63167168c82adc7b8e0cb719b382fe459360db699b3caa644d223f9d17cc836dc1d5208c5189c83ada62cf09391ec3832da7ccf3ca7073283e94127232671ec3832ba64cf1fcd1a338f7547b0e0d2e9a33c27c470d6081b054d8366c16b609470693827b41dda3da70484826444e4e09d09ed3c300413e20bed152c8fc647c920ec105c4827441ac20dd505ea8db1c1cba32a787a38952419293ca78be987f34164a0e6318938fc9c2fc62f4717154fc9e180230271d2382a7a4e4f0c01052883b0413d60e1b06f58246c180e0a4706638926c6d8d31279695827ac3fd60deb040d833ec148e0fc705ad8a09c5a7a2d0b05fc8b26c15dd3827964d82fba504f2f4716124c09e5a02081b0ff585fec1c0e0ec105f6829546b123e1505ea4f71e11fa0ca9070c833cc15e60833051982fcc10160b1914184db1e3f9a3f2c9363c991c1a7d3ac785f68a51c193a274717a38b8ac1c7209390737832bc68923c491d23825fa5e8f0bf9164d8307a4e8f2d2b04f587fac1bd6081b07e38f1ac584a097f1ca3c2fe44d5929479cd589eb45c8e3e47932383d3a5c8f2d2b15ca8fdaa4c8f0b251d23ceca44f523c469923c2a445d412247871c8dee2788f26910739825cc5f323f9d0419828cc19e60f4b0455826ac10d608f312ea4ae1e1aea097504aa8220a7b0f0ca916c3cbe644d213587860982cb4156a397b065a4c61e4d220e7306b9820cc12660cf304c5820ac650f080106f68e0c41c320a19068e83f041dba0cd49843cfc1c7f3609be9f83c33d444552f0784f8827b46d723e6a9d83c27c41cc609eb0ff5837ac10360e9b05ad824ec1a4e0bd11a5982a441e320a8911ce829b41e0630c49903c2f4419b20e91078c4b01e13e225fb0576829b415120a9105e883a6c13360deb0bf5838ec1e8e0e27042d82b6c17f60ca71a7d497ee13e20f2d06b682a244aa23c0905a4837ac10360ddb074d82dec2fd60bd104938b42269f709f105f68398c15da0a6d063682a2418260a911c04831141b620dc3118489784153a0895078c8a6ea72f70afd044a4a5ee13e209ed16988291c1a8e0deb050d8256c1736327b8be887f4410a22190963dc3c6415120ec5066c4e1ee18020a471bdd837ac18c23c4097ddc2bf4116937bb84f88291c1a8e0deb050d8256c17360bd1054882a241d8a255094ddc3ba4437531bb9cf48f0ea43770a91079682f441d36099b05cd837ac2fd60a1b065d83c1c1a8e0ed916c4831d415d930bb84f8827ac3fd60deb040d83a6c160e0a4705ad898ec15113d3b856489a441ce60d730419824cc1f66098b07a583b2c1c6630da931dc2a441e5a2d8905e8829d415d93c3b84008260410e208c91348839cc12e60d730419828cc1266098b056582f2c4fc2235b194d4f76e100208c9056489a441ce6097306b9820cc1466093307d98262c1e960ecb056582f2c1c6630db04c088d6c4fc208f1194d4c36e116232a905784fd6e1e5a0b2d05448304c1d8a229110888954246b708f504ca82b525ab7083905928af524ab70e9104c282e6252b70c0106c88294416b20ec10485827045f613a5b8fe885f4464b70a511f024896e7f360cf519a582c941a4a2bd49c2dc2b541b6a305b874a8fe9240b717cd1b404fe6e100208c9056489a441ce6097306b9820cc1466093304da83ecc13160f4b076582b2c17960e3319548d07411620981194dc2e544bda0c8d066a4b26e7f3a26909a4dc3c6419b1249b873a83bb27137)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf8f050f8387c1d3e0b9f07cf8297c1cbe0bf10ff882c7c2f9a0c9f04da9e9841c7225590757885a47e0e4aa106b4825a4b8422ab120d05e98618023f07044f9e284427e0eaf10b48d46419de0bf92550829a41ad2096920d0820cc1ee60cf304c5838641e523be52e10835bc125e0e9104c28f64417a2095105288dbdc13820a21049082ea4438230bb074e8205413460dc307518a56c19aa0bfd054a9c6841bd60cfb06b28f0bc4ce171a185f683d1c158e26d6a0d0c20043fa617cb04c08baa415e60df3051983ccc119609cb04258c36a95430a190679837cc10660f3305598282c19960dcb04258d2c410e2329b05785e28618022f051c4e8e96c1d36099b06cd82e6c1bd617eb040d8286c13d60b1b062d8256c10760e3b065d82eec12f608fb0ffd8321c1e8e0aa7068d82b6c1e760f7b05fd83c1c194e0c27077d8a9bc543e0eaf044c885a4ac420ec1195b82fe46a320ceeab10c3284a842083306798386414320f2906b48ef941ade5c2112ad824bab843080106f6832a415522b00aa10c200417da1fd305598282c13020f911a58822c46e620e691a0e83a7419de0bb1158482a72af83080106f695b0410520c290514838a410ce0d37079b82e3c189e08cf04e78373c3f9e082f05808393c136a4ec138e08a944111d71c186a8907047e0e0d4ea0e0c84fc74b62f051b1f83a6a9d830e39165c8223aad830ded296082074183a0c970ffb822fc44b60c7ea960c20041de20ded1457832042fc21fe1040882e9c18ce0ee705f38345c152e0d9705cb8eecc3fce0cf5060b979041c72375906b3955041c320a190554835a41a3a17cb0fe5820cc14661ff3070582094144a2d85054182662aa830cf30579820cc14662485040583a1449e9714187d98d072a283088504548386459920a98af20c300413e20b2518cf884fc1ace17cd3a408254414a208d11b7b828841242778105238391c1bd617eb04ad82b6c1e0e0a890796821241f0a0d85075a83c1412ce0f67053e8266411523bd104055de0613e27d8106b6829d4196a0b070443837ac1436095b071383b6c7a497d8184f88398c15da0b2d079682a244b820d5b046d8206c2fd6091b072d82dec1d4e0f2705b88304cf9026681050c8e5a4950166818534839a411ce0bf90791823e295030e5906ac8251417fa2f8904735f2061c8a0ac50473839a46ad174818600827c4b6024e0107138249c1e4e0deb0bf58246c1d360a87046d82f4419220a911b7b82a241cc20a6d1b7f82bb2b6030c0104f88291c1a8e0deb050d8256c190e0b9b05e883244152236f705448398418c20a6d05ba8954417fa0e4506628b61411ce0a0b07348cd029c0309f107319f0041bd6095b10df835b4165a0f2d060982a241b260dc517bf5f00618020e63074d83e6c14f60bd1064882a441d2209b11b7b8259c1cc20c611d7f8356c2fd60a871b7f82bb418da0c1305098921410660cf3070c828641e5208a9073483d9c4ef20b851ff24dbfe1ada0b3504ba4ebfe13e20e6310df82a241ada0b2d059a825d418260e8706e28286c2fb60b4897bfc30041bda0bed04f58316c10760bbb04bd87fec190e0f4705538954445220c61054e835541bd20ec107b883a7416ea0c9105fc83c8c17fa0bd106bc8bb141e720f0504c28259c477e0833050585f2c690a0d5891dfc298c19e61ff3070c8286449ea0d691d028338a437f09f1073182bb418da0a6d060982a2414260a9106228921417a20833074d8266c19e61ff306f585fac1c760f3b0653822641c320f29051282e6412ce09990454829f475920f66909fc354444be263f1b1fc37ac62bd263f8600827c41d360b07045382f4419220a9107488dbdc1cc20a6116ef8249c164e0f270bf58286c12360abb069d8236c58f52ddf84f882fb41cc6275f0576831b414da0c1305448356c16b60f5b0bf58206c14360abb0463834ec1e320ed9066c831d416060f25054e8d2445f75275f8731835b4165a0b350609825d4138a0f0304c38376412360dba98afc256c1c760cbb0ffd8321c1e8e0e2705538e17c40bd225f86a38e1ec14360c9105cd82f4270bf09f10731835b47eb5205f84f882bb414da0a89054882f4413360d9b0bf58206c15b60bfb07838329c184e2fae98cfcbc14713a3a5b074d8266c1b360b9b06f585fac10360a1b04f582c6c18b6095b041d838ec19760bbb04bd823ec3ff60c8707a382a9c1a360adb079d83dec17f60f0706538309c1df62a1f15378359c113217cd17f74a87e180209f104a88294464b60a89076083cb448ae084907908c64415d92fef84f882fb41cc638ef0576831b414da0c1305448284c188a0a91042489214521e0d31041982a741f660af1060082ec418e208e705fc8ac24656e0ec09c77c300413e20bed0731835b4165a0f2d060982a241b8a2291146882a741d3a2e6f0760839c411ce094507348cd046e612e6f860083604556e0bf907b84a9be13e20e6306a88bebc1ada0b2d07968304c15120dc511488844451a12faf8600827c417da0e630576831b414da0c1305448311415220849148782a74160626af075a83c84112926af85f68398c112609fd078c8943c13b217dd061e82294174528af86f68298c705e0a1d04218310c14860e0f055f8ccbe1cfe08011cf4884bc1302087105ca825345bd20aca9097c22c4182a26ab06c64d8be2fa21fd1064882a44645f0c0115a2827c2785f0e9b05838291c4c75242f85938304a705f080107788298c2f9a2ccf0740830c41462093106f885fc416ee0af71a0e8f0741f660873047a833d410660a3306658372c119625ed07aa83a3443a2091306c64b33e10020ded17a783d9411ca206905af4833e19ea334a9fa7c23141af12f4f8600827c41cc6378f19c7820b4185a0a2d06fb8333c13be0b3f07df82bb473d23b291fd48291c1c8e33c906f585fac19ea09eb0783836fc631e0ca105ca83b0419aa0c9106f2832d26f1f0801078f82a7c73d2398e99c7cfa3c197e3d8f853f8e7a44b1d358f9e9d8dc3a4b1f08011cc7cc63c1402) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fc9853191f241406080335e451f26e1920d952e109a922d79346892e10820541afa6dc917568230cfc120ce2b6e4c24ac1a560a33049982bcc18167608bce4c3bc43ffe081518588d10441d20f7d0fe5820ac10660a330499823ac15960bcb0535835cc1b5a0923050482934125a6108b164c200414160ccb06e585f2c165620e907ac8ecf413ba0aa10611897b41e1a7088b864c20041bda6e4936a48335413160d8b04258bc9410660a3307998a3c43fa60e6b0495837cc130250e10654834741ad20c18b6a4c20041bda0815060a8347413020d690fe9830cc10660a330679826ac1c160c19110e83a0adc9308010be5828ac10660f3304c582ccc4f920cd4b524c20041de20a6337c4820541afa0e831bd8826ac1b560833051987f4c1ce60e6b0495826045d5a0b1106e08230c14120ce304d697222df13080106f68298c1a3a17cb0fe5820ac145623290419828cc12660f3307aa822cc1e960ecb04d5821ac1dd60d7306b582ccc1d06098107be8338c1d865e89055882c4410415e89877887ffc14120d2d04d69f0241519468984018c2c468825c210be5820cc19e61ff3060c829647b315c89840083a0c13560bab0419824cc3fa60b8b04c0890a4182a4108b844c200414c61fff2e8483df419c60e6b04b5835ac10660a330499833cc15960bcb0719836b413020d4d04b48e01418315d09853183a0c13560dab1478820cc14660ccb06e5839ac19d625ed067198426111a0f12a084d982451e17e098735820cc19e61ff33b04c306414b22318b304c298c1d0609ab06d5820cc14660e6b05758874419c67c0984268294ab813385b1e055b02618020bed0772827948bc1640986008258475c17809877896dc417c20c0905d38319c1dce0be7068b82a5c172e083929f895f041eda0b6d055282e9413a60bd3362891dc2a7e322eb1cd589c6c10360e5b0bfd8309c2fa62f0717358291c1c8e0d4706f585fac14360e3b071382a9c15b60f3b076382e6c180209f13c7898784b5c20d67044c96c0411a2086104a883b04151209210510838841e5a67e104249ce44675578f18600827c4194a09a507d2824e47ed2541132889284419220a91076082a241ce22550a3b8c3994e4a22800adb8c300413e24c712f58820c416120f09043b8283c161e0f81072085f4cace20e91065b87f64eec27a711d758206c11360de118c3889a4156e0d512bd885f42ace34271353882f64f4e30e393e3882adad4e33aeb040d8226c1bc257b10fe8509c610727760be38cc61c44d15c7186a895ec417a14c718600827c411820a1107088244411120c8907d38279c132e085705c082904622e4bb105ec8d63c122d57b1874d82e6c1bd60a1b07138351c79714bb1873182f441d36099b05cd837ac2fd60a1b0ffd8321c1c4e0bfb07838351c6b0e0bed1e5c831b412ea0d750fee85f341aa95eb1841c8300413e20e632698820b4185a0a2d04fb8333c1d3e09df07bf8278c1bc617d305768291c1c8e0d4706f585fac143609eb06438271c1e0e0ec705cd99cc4cca22d1904378354412ea0bd107308c5c2ce630bed0641838e412726331065a82ad41aba0dfcb198c300419060c9106688ae1c1d814d3187788298ca2a21ff90602828141c0a0bb707c78387c1f3e0e5f0ff890344136a17d33bb093a445e0e209d173588bac148e0e4706a382d1c10360deb0bf58286c12360e5b05bd85fec1b0e0f8706e38309c1c4e0aa7056d83c1c1d8e0ca705cd827ecd9a267d10652824e4a8226510b3e8c398cb5c20eaf05868327ccc2221692f6883c94b3a20ae3226892a844d5a0a690791835e41f4609b9108a5674618020e6311ee8304c4aa230110630832446ded5ed186008398c1aca539107608398410c20bd11ef2834441d220c13049795044165a3ac928a0835bad9a30fa505fc96b8419de351907575134617da0fad05918333410c60bdd1d325434614323969159850346b2a20e650652826941f4a09390600827c4eec24e91178388bac4e360a4707238351c10360deb0bf58286c184e0adb076382e6ca8225d91064f56546c3c2725114009dd84797151518be996642c2a309f1071383c9c66e20deb048d83a6c11b6327ab328c291c1a8e0deb050d827ac17364b90b928c389c1e4e0deb048d83a6c11b66ae0b628c300413e20e6306098389c124e0f2706f585fac12360cdb06ed8236caf2236f7052883184622e0b4910c855e46180209f1064882884622e08491a0052e46dec20c00b9c8c3a94a821539186008324414423a5117105764694220c91054883b044aa20a890738825c44d595991a7709da42d323469124c8c39ac1ad608330499833cc1316082b19438b0429d23356b04f85da466f1e7de13bb0954428d233c4927888b044e9c2093305d59d24410660cf33e48c28641c32324106b497082e923080106f68298c3fa60b2b04c0825a491c20b95040a8347468820e8304ee83df44c094f1186f68305419520e19067982bcc1de60df30419828cc12660f330be5824ac1756084b28708d72419a95511b50891042ca230c01073183b4415a266111ad582cb41e5a3bed06098954445220c611d3282c8c1e460f70b308c300417da0921148a82252d42331871b8752846180209f104e88254414a20a89076083cb410920f2119d55504642822de11be0510467b1e0c0123f0828bc10820941117589c6c5e0e081b06a38226c14360b9b06f09ab82cfc30f8505cc51f8695c26be11eed825fad7c32f072d708f76c5a320faeb1f0c7f4476e2297abef0c300417da0ee504f2820fc1c7e776122f0cc91c13e2271b173582a2412a20a6d04ba58786148e0d4706f58286c1736362ea770c20041de20c310518824c41be223ecad70c354444bd6ae19918827c295c309f111958e96c794a0f2d074d829b45cc16ce19dd9833d4182d74e1840085f2c145608330799833cc16663810a470cc904172a28b0a870c298c1afa2ead07418230c65216f618be88f6e43fa1776187788298caf821ff90602828141c0a0ae705db821dc1b1e) (ReplayFast.packedGroup 6 0x5e058ffa9b816daf224ab040d8381c118e7f38a302d881414c57a058be9969e4c0096a05a5fc92816164a0a631420988161ce60b73154e820cc1e6609ab07b589712a80b0b25108582fd4113d780586f68298c1b7a0bbd0ffb92be4186d6005bdfc833e4f5f20839357c957e49dc209c905fc8b26c11ad7bf9aefc9abe4f5f273f8a5fcc7fd4579173f984e494fe63fea0bf506eb8fc1c17ad5df9bd3c957e4cbf14df984638309c5bd955f984e48335acbf371f90ffb8383c18ae0c3904fc93b82e3f309f9237c547e615f60947101083bb413e20e6312958998416a63538b37cc3bd4421546f9ad7c9ebe613920e36ad7cd4be4d5f309c9061b52be65fb20982b97cc3bd44ee552f9841c82004139209d7059289a441ce60d730419824cc19e6098b0719820acaaf209811f54837b416ae6f79168a83d5adef3080106f683864433a0a19046b823a4174208c5068e82aa41f3a0d57150c83354130a6578b6bcc27c416b60947129e555e6748e17d6b2bcc359455320dd6bcbcc300418820d41046f88baca2f3081b044d8381c13c20c0105f682b941dca0dd507af599e62faa58b905ea5e9e613920956ad3cc300417da0b51286c91ee415820d29059482cdc1f1e0bcf061782104129e0d0d04fc820e4c0f20e39064795ee444d16079bfdc82fe4ef717fb9968c8323ccf7208c53bdccb26c131d57b99d638f45acf730d511a8b51ee61de263b9040487fdc1c1e09f9041c93b82c7730c0105f690b64b3720ee504f28387c3fbe363d04fc820e4602d59b9b59c833e41f4a4739068693b6462ca2145040d87fac1c0e64b90600827c41cc6232b1e52829b418da0c13045682a2412b60deb064d83a6c3fa217d112628a86ac9730c0131f09ab6452f558b9860082fb418aa3374b85cc28641c320b6907b48ef92fe730c0105f68db1c572a0c55052a8fbb42fa94739858f822fc10723576b59cc27e4107264392a1c82c7c117e2d1905d7838e463623f4b1f158354410360a3b05bd8e7a476522c29060082864433a0a6906f7823148eb231e70630837ac1d82095b04ed832ec1c4e0aa71d47822441bb25b2905e883c0c4bba3f452f34550e61a1a3dd4b21cc2c9414c675d9071c824e4a07208e311ea540e6dfb20f752fec8b464fbb15fd99e9582c7adfb30ef1053190f64100a0e0505f887fc412c60b630757824bcadb232891e0d50f66bbb27dd9b6ec82ebabbb34dd936ecc34347a554dd99cf582cbaebb33a2b058f822fc13e231b11e52829b418da298912bb8e8f415122d19157288c74175d4ed99fa58b4aaedb36a59286855b6613560bab0419824cc3fa6231ab56cc3cb41e6a0c9114f08fbac1ba942d986f68298c18860e4307b1828fc157e0d0d1c95833e4b1b30bf9040f831c486b170d99bf282932a1b30ded053182d549ab2084306218290c1ec60d9707078ccba8eb30d5104628c9a463ce3a6506f583c8c57ba2550a1acc20944d220c791e8c825ca9ab32d5b0fff924a41dfe0dff078b8225c17ee17f707678267c1b3e0bdf06bf820e494320e39049c9086418de0f2f061a9f164d8b16a5986f6835a412d20d1d2e108aac42f957c5984929264478916c598fff93ba41f8a0c253bf482be41df2087f25cc839ac12d60d6b0419828cc12660cf30ff9826ac1c16082b2b0c835f4155223191d2083a0a973379193b8c90a64a3325d9904b493f22bb330ded060c833cc10660a0b0be582cac68820d1d074182564d5d23870a8ccc2004195217e904c09aa643f96232905198382cb5320e8305ca990a2b5330a83110e5aa661bda3441068e83a0c1f2a7a28a14cc20041bda09ab05d5820cc12660a0b0be583bcc68820d1d06b4830641eb209590654832641302218b05c898b246061771986f685fb41afa0aa9040a8f2c4ca320dab05d58a3c414660933040583bcc46320c19052c825a4d4916519a8709b7241d0579198fe9830cc16660833051983ccc19e60e2b04d58382c14565619040a94382ac330ded1a20834741d060d69110e83062943361e9280c9f06419f27928a10cc7ffcdfd17c198fff827e4164a3f0713b982efc1eea0f491d2d979a45a321fff2f54831baa0331fff0752836941e4a4fe937f4cfc1c177d4fe984fc99fa2efd308f51379944a2cfd317f530a88398c3ffe3a5b074d837ac1c762d1906379e7a41aa24ea9060983cbc170a0f6f04548b61af3d31fff0637835441e063e1b275483c62c3d31fff1f8382efcadd25629063753ba63ffe6991043f55ba613f20d510bfa83d24f2524ae8b574c365471494ae98fff93aa41e5e5ea936d48300413e20e630fff935a419760abb075d826ec1bd617eb040d8286c1d360cfb07dd8249c16f617db05e889eac18420a9106b28dbdc15120c61053082d2412da0c13164d82e142fde0f3904bc535a618027a692f3482f44184236f705308ca3c19b20d65078c89eac1a760a1b0593579a61d360b9b06f58286c1c4e0efb13d583592f4d30c0105f68398cbf520bd1074d8266c1bd617eb071d83d1c1c4e3a8f078383c6414c209d91b7b82c0c1e060921054e8304c15fa0e93075a57ea618020e630fff83444184236f70530833641bb20919078c83c0ca2820d3b07b78286c170a242eb6d4c300412b60d5b07ad837ac2fd60a1b074d82aec1a760bd1078c8308419b20a611b7b57aa63ffe08c5349453aa6180209f1073183a4417a20e9b04cd82e6c1bd617eb050d8256c13b6083b065d8389c154e0adb0fed83cec1e0e0ca7077d96ca41e4a0aa507628271415120c130656827f41326084914878316416420db9063456ca613e20e6313d5835941f0a084505448304c12da0f0305a483d4c1bb22139073c88f12f2531fff2c94c2fe4d2532c9b0bf7524a61f920c0d3f14544a6b8120ad505da8c16afc53662936708833c11ee089f1843558a613f22d18b314c30d413f27808bd14c37b414c60f7d064c825641c16090b0519824cc3f96096b079583474714a0ce2b214c280c10063441107487f2c10660a3304c5832cc19aa79c9053882e441f41))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d30ffa8eca46e522c9b168c8339c16ce09c906d383f241c720bd1074d8366c1bd6081b071397952cfab0e630fff977542fa60dd307698367c18260d27040d87facc2a95dd584f88398cf2aa7555266a83414160a091f0684992945a560ae107e4827ac17d6336506f585fac10460cfb052d830ec1af62d0b071c826bcf9aa0aef04a2839a448322378be6ac228c19460de910a45335610020ded32aa827241dae0f4913489c954fa2a0e7306b98be6454320833049982aa419520cf30719820ac1a3a0981124a89c5ad6ab2281168d8236c1036091b079397954baab08d71d94892545935755585c793a54caab0d0d07e48f752f2ab1fff05678367c1bbe1fff3f2a985565a56415584e4820dafcab2669372a57956118e4454b72ac7ffc3fd6081b069389eacb0aa6928bd2acc6c4e7c95a5593d58e1aad4ab1fff33f283cfae4ab0ded053196e54143a0e1d04218310c14860d97070799e54f5f14455a6fc8ba5442c9585585f68398c13d60e1b19b2837ac123608a3079183f1c198e0a9d17728304acf2b3a2b23cac2afc4c82332eadcac20041bda61953b4a82d941eca08e506f3829dc149e0a1f04e483b5c74560b5f065e966564d220e7324cac20cc13160dcd066a5865610520d8f06279e05474564e9584e48395aed2b0c0105f694854f62a0ae5077282f9c1cee1fdf344a83dd4a3f2081b0703912541dea0cf504eb9b02411bd449587af82754127a4894b44ad4254912b7a0504e682b7aa12b093d278a947e410360e0704ea970929e2b0c0d04eb82fd411be50151e645ec56862a0c67059b82f3ce62b26693d02827341e9d4315af0a97452fa2b2669168c57456922a7515268ac2724134d7515bb0a9abe413923b291b949e814139a17d6a48ace8ac3fce0b77045f904564cd265053d025785616aa56152d1291852ec2b09c9062b558561dea5a15230ac3734197a7a04ad0ac325c134e0cbd1d5195f92a42b0ae707c78387ca82a4c15058f5b056964a0800a60ac8854b64a7a04aa0ace8acabf16415b0b28ab246e517815b00a8393ab02b0b73230283ccc1ed63c48a80ac30e4c44960158433834dc197a083904fc8b0a4545577e5aa12824daafcb0b51249459f963ffe6be5041b83bd4ac496be585a89e894a1b173e5bef29b794c7cb1fff273282efafbcb43653af29b796fc0a09652c525d7963ffe4ae507d282194c2ca08372b72907941d360deb07a39ec1283cb17d10fe89c394ee0a0b5b18648ae52adcb0c070703837ac1036095b06cd9c39295cb0f490fff82724106e6f6507a38231c1bd6081b074d82d6ce1ca0e39049c831bc1e5e2c293e485c396180209f10be887f4412a20a5113845bd963ffe2b95333c8301c120e0deb050d8389c144e27ab06318218c5d2a6928a1b2c27ac3fd60e1b06f58206c12360c0707e38349c198e496504329059292cb1fff3f02964a482c96165857a9281282cb0bed15ca89eac7f2a3364a732d29944f5609f92d328219410726c64ad32c20e41e927864a532c389c1a4e0deb040d8301c3fd608c71b555b19613f21fff3c3282fe42fde446593348b26af0cb5b051c358206c1b3626690fff82724106e2247168c831badf4b0ebd177282f547dca0a26b3d2c27c41cc609f9225287fe4120a0d05042f8257c2fa654a513349ca94f34a2b9507a3837ac19f671a4bcd2cb86c1c0e081b057d9c69613922691056b839cc1ae63f9d0419824cc15de0cf30719820ac17f23ea906b2838e4135d72a584f58386c1bd6091b06038331c572a17d5068a8f3aaa94b0fc93252c272415ad44a58be99a294b14b08652f125a29613e20e631af5820b413da0a4704a3837ac103609eb07a38381c6d55672586768259411d97b25a86c8315ab64b0cbd058f5ac96b24a0dd6a592ce26ce1720cf30579820cc14660c8b0445831acd44a0f3106788260416d20878ac92c2ddc163e6a04a492c2aa419523954a892c3f244af22d2aa092c32c418e2341caf12ce1ac10362d1aa712c32f45fb27224ab12c32f4164a210b3d12c7ffc74295a25865e93092d44b3a1d05618c252e44b0ded13758298ac44b3bc925025089692520a36be12d24a415ad5c25865e83d7ad84b4929049b53096192e0d971dd95509617da0e6307c18250c1a860b4307a1820bc187e0b1d078e83b8caf8a0ebf27e2c32f41b9a50d8abe2c27c4cc8a61c506038381c1bd6081b062d8256c170e0d9b04a395714cb0a0a8907328eb62ab8b0c0104f883824ac8a09613204827441cca0b8904f65871613e217d3246283824d98a62c5065283e941c726ac506f583f1c58496ac5862d820ec12f6213706b858b164a02081b072d83e1cac896cc5860083604d70a68c512808206c3fd617fb29425a3161f4a2c24a462c27c4f68a0c49052483bb4128e0d47040d8286c184e0b9b0be883e941f457b458600827c41512095b06ad82d6c1bd617eb040d8326c1d36084705238296c3fd60eed04f6979141b020f6104b0990241baa09d1049c94912bc8b0c0105b883b041e9a6f04ab22cdbac16e16645aac282f641cca0ca507d2827e4f88a6244a922c3cd4132162459612885e41f8d7c45ba228241c14360a2716125d116b70a0f1104bf9fe14127a5f0505ea8309c10360d9b04a38926c13a17f85961283f1c184e0deb040d825ec128e0b79102d8c2cab70b2c2535c2c30041f8e08270613837ac2fd6081b04f582fec128e44850760556162fa67a84b2c2c27c4180e0a070703837ac2fd6081b04ad8311c1b360947054485f443fa2322f04a483244155a0cecbd42c940410360f8706139a2145c555285860083b04e90a17d10fe883584152220e4ba42c2e6c14360d472242c27b41e5a0c9514d85a21619f25f0530428273412fd6085841c825fc6dd63946af82c24f41b456f0586ea8345415597705860085f5417aa0d2117755ec16572a6678ad82c2fb413d60e1b19b2837ac12360c0706638ae542faa0bd5048a820f41539650586e6827341a7d790586f6833cc1de60833049985f2c175636f1068e5f8162fa6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69ed307683bda923b1fff3f0e82f7c107e0e3f39a65f876ac3a2b9104e48eca4e3da0a7eab0ec398cf43a0be3260e5e876983a5a1d8fff945341afd4a1dacda9cdd2e43b1fff079f83d7c197e0b3f07bb83afc82594c1d84e482c9457223b290fff9ffb41a3e0d9f06af82b5cda5a50d90fe69b932ffdb0bed073187ffcebda089d04a18350c1bfe09370be9943641d7e1fcd33268b4ac593609eb060f837ac17f2330abaf6c7ffc8bda632d2cf6517b63ffe69ed2cf6ddbb410fd69ed87e49f3b293db09972ee65c7b61cc61fff2a769dbb410260eff051b83f24c1d976ed8fff9ebb41b3e0f4930765ebb6f9da50d907e4983b418ee0d1f372687f341e3d7ced852b824dc13ae6d2d05aa94532a9db1fff06fb8277c1afe0f7f067f87f5cda5a50d928a6583b6feda0f8d33b65fdb63ffe0837052b824dc146e632cabb6c7f34da59676d8fff9436496da0a0f275683bfa96db080106009e9b4cd5a0cc1058783ddc1a1a17d30fe689ab417f22a991cf48b464c8da0ab7150c832dc118a336706b28261413020eb70438832c4462a2a691a0e5e9b63ffe0dff0bfb82f7c1e7e2d190637838e463621fff100989eace0da0f2f3236ce7a44d220e7317cc820ccfa6a2340b836c7ffcab5a2d2b164d9e4a413d60beb060d85fbc1bd617eb050d8231419f60d7b063d83594648a0985079c83dbc16f20cb105d89f4b44d2155ad8fff89a441ce60d731fce820cc126617ef0679838cc17f208c511a28261466294eadb3568277c1efe494cb356cb4644d220ded05f68398c1ce6097306b98fe7410660a33049983dcc19e60f4b0455821ac11e60e3304158be64462a0a191cea9f4d417520d9d074182ff48e5a632d043e831f4a969472d85f68398c1a860f43075f85f4c3f9a5734b196db4b43f9a7a04be96c39cc10667140b696d58b41ebe0cbf078f82cfc129e1fe72096830e41bae0fc93d0283034d859412dae3a9b0b41eea6b25048696d34127d562dabf2988b4f84a09a7211287f5ca7f26c2d07a49e812c45b0c39077a93094b85b0b2510855b0b6159a442d05cf82c7cafca55f8a216c20e4df9a0b77045f87f9c13920dd707e483e342fa609f917a75bf36f79a0c9723e682d441dea7804a3e6d4364186d7bcdabf29d8549a2a09c90beb827e4164a39e91d238f0eabb9b0c0104f887ffc1e8208c105f08284411120fa704f38225c1d2e0f97042b92b34159a6acd05aa95f941b4e0c39077a8245c67b23c49337c5ab363f9a0816a566c20e4e99a0f753e6683bd48e997ccd840b9863413f26c8d351a5d336b69a0a173ba68205ccc9a0a0d27a685f4c13920da704fc9a8d41f4a27892e3882d9a9e9b0fc932465dd368e9a0b2535a68842a8e9b0da735a694362b69b581513485ad361d9a0916a5a6c3d7ce69b1fcd2cda54d364d22083107d383edc13ee080f048782ddc3f9a17d304e48315c1f922e1d2d3c5253619fe0b3f28a6c7f34e6e9614d8fff82fdc4d217e4db51a99932bc9b0ecd054f5b9363ffe0d9f062f8357cb419664d873187ffcb89a17e3042b82c3c1bfe09c9049b834341f925424ae26c7ffc8dea784d0ffc8279c10ee6de504cf5e1361bda0a630fff98634143a0e1d04218310c14860e4306cb83e5c1c1e0d0f04af827fcd71a0fc93d7c5ae362fa609f91a0c839fcf40a093d2c6c8a96470d60bd50bea8206c152a0de504a3880841dda0e2d07569c3641519618d8fff9da341d2e0c0f042f9b79415fd768daa06820e4180209f1224682f8414220e11044483e9c14ce17e73a46833e4d91b0bf922328339ae91b477506e89923613920da6a246c7ffce41a508d05fb85fdc159e5df4a846c300413e27a0d041882c241e6e097707c09743419ee5b0d067c9e432b61b17d31c358206c128e0d2704e48295c1f923cb8ae86c30d4aa1a0fc9320a8295aaa1b17d304fc9a434f21b0bf92232836dad21b386b152c91dd41036094707769e8d414ae17d11a95839d4df4a36c7195383752f41b6de52d06c3edc171e091f39ba5c83610021fff044083204174e0ee7078b9f8141f9262f4aa06c7ffc17b20a65073283e94801a0be105d383b9cbc0a0f16a006defd410620f3704bb827e413920a57071c9f454156d7bf58fff97bd4c7ea0a6705c797814159d63f58fff937d4112e5df586cf8377cbee94df58600827c483ea0a110708822242fce226b050b990541b4e477504e8507d6e6ea091f370257bd63ffe0fa707db9f81417ed56f586868369cf5e946f58ffa973d2f5eb0e57076b8269c18ae0e37061b9cdd2c5eb76153d7c93454e6e95cf58fff82bfc13fe0f1705fb82b3c133e0ddf0406820dc18721fff320a837d4177d40f58fff827244c295f7584fc87ffcc7ca6415041b899a4f4a94775874d8366c1bd6081b071396952e6eb5c75059f999d43fea7cb505238251c1a8e0deb040d8286c13d60f47070382e6ca2ea67a506df545d6c82a1fd707e485f4c70d62b9507d287f44ee0a17d0b33ad29d41a1a0a0d0feb990541b7d4a75be5a8291c1bd609eb1695827243fad5c7584f88398c8f6a0905068283c7c2fa609f904e482b5c1f920d0d2bda9a8d470d6081b057d835941c727d1504d755ed617f24465057751ed6976a1ff517f29905497f14bb5a9da83d24822953b584fc82724dbca55b50be99a8d417f24ed92eaa556d612ca086507e482724d6a959b5860087ffc1a3e09df05ef831041a8209f9255a8275c1f9217d33e8a836bc1c72769505fc9119413dd4ab585a89905497f2797928bc9d2d2f96b09f10731820b4185a6724ba5ac25945a3554b59f5488674462a0e19050c829bc3fde08ef0794829a4fa6a08c50457828e4130a3dc107cc55cd66e523ea910ce88c5414320e6f060f8c80c14d23f4f11058b092fa6b08012492837b2da6b1fff0733822dc109e0ccf076785f3c145e56350566938d413f21fcd04a795f94164a72f904ab538d6197a1fcd04a7558d6e62a0fc93d3c518d6179a6c14bd1ac25dc181e6414b51ac300413e21fff33ea828441c220889053385f9c112e) (ReplayFast.packedGroup 6 0x3ffe402304148299c1e6e0d8f05678373c105e7182a011c3bc43ffe5bc30418820241f4e0b3705fb8203c121e7182ade1c3bc414c61fff2da187fe4100a0c0505028381415ce09e7043b83e3c143e0e1f074f8267c173e0f9f052f8397c12c640c3058f85f4c10725b2504fc82c94b9866cc32afc82d441c72255907579fd0c1afa36bd17f888c62b9870fc92afc5b30eb1867a052bf28fc1cd85a0cd707ba95012b1870acd290a85fe417f20d6f231a833ba81870b5527a15fd0ef92276d904019e4129e871fcd0be9999341e9209c9276c8335ab6876f83056694d0c18ce4782a9a1c7ffcaa8617e7044b83a5c1f2e1fcd24818205aaa871fff2f21825dc2fee0c0f068787f341eee0cbd399e95f9418720a56af21d440c3ffe464305ef820fc1c7e7182a321c7ffc9086724307c19c60c13fd72438fff9710c15fe0f1706ef97c0ab8876d8324c199c0cf086490305ff820e4bf797843841c9ebf43f9a0ebea421c7ffc137a17df0bff83bfc92061fcd065f5be0eab0667830bef85ffccd056783adc191e0e149e0c2f208156e0ee7060977068799a0ae7071fff3ec1827fc1bbe6682bec1d360c1f2e5182b6c1c30fce3054d83b8c183e0ca30555838fff82f84174e0c67078b82a5c93070b9738c1c20e4f5f951838fff99a0c2fce0977052783b7c1bbe17df061f9920acd077e03067c8319482067283060797c0ae5074283074b820e4d9194283a4419b4f4890654832f7e830e43fad5483a89e9920e1072487ca241c7ffc15fe0837061c977f291071fff28819020c15fe5f02a041dbc0c137a5f03841c977f2de0767032b81838fce2055703a3819540ace070d5f388151c0e17da0e6305aa999345a5609eb06f583f1ce206094306a182ffcbe0a0839399e5540eb20608bf075f820e4d5795903a481820e48f794903841c946f2e2070839367e5440e1efe08392f7e5040e10727402bf01c20e43ffe74032d019e80c137a0e9706079500af4076a03399e5680e1efe5efcb501c7ffca4067c030bfb5480e3ffe5c03077f9f00e2fa64802ae01c7ffc900617d32c015d00e179e6d34aa01c217c3fbe0bff2fde82bfab0070dff05ef917f29007500304de977f2a0070bed2f7e90ff4113a0857058782ffc584a733d07e3837ac13d609c9049b98ff416aa2d2b332658ff6197a0ebea1fedb7f4181e5dfd93349ccf2dbfb1fff24fe82bfc17be733d22fec32f43ffe0f3f04fc9f93293fb0c013d7e82304bb9a0cbd04fc99bf2bdfb1fff058b837dc1afe0cff3d7e59bf61d2e7e4d040b5ebf6d9fa0d1704fb8233c1dbe09df05bf823fce67a0cbd3eee5b3f610020ded33be830a4145209290433834dc189e09cf0fe7980541c9e09f934ce966742ff20e8f054788b2c3fd1677d86f68298ccafa0a1d04218310c14860d9707078257c147e479505aa85f4c3f9a587d3326595f610020ef1243e832042fc21fe1077382f9c192e733d065e87f9ca8fa17d30fe6999346e5217cb0419826cc1f660f5104d383f24a8720bf90bfc8385c11ce0f6704e690492a8fb0f750be987f34ed1a587da79e82724f5e9487d86f692ef4183a1ff7042f87f7cbf7b47bd045f85f4c3f9a664d279e9abe28f7b5bbd05a893f12b77b0c37077a93892977b6dbd07db8247c1a3e733d065e9e6741e3d6dbdb0de82d54937a51bd0400837b41eca08e5065e9dcf2937b08010740946f6197a733cb0dec20041de26abd0740830c41462733d1b9485f2c10660fb3170e8d072d57b72bd05b292d32e57b70bd215e82d7c4cd142bda8a6820041bda08e5067285f4c3f9a664d04e483b5cadea0fc93e2e99552e17b733d05af85f4c3f9a664d04e483b5c9e7b0fc9276c5dcf616be4b3d076b827e4a5ba3c4924ca839aa967b0ef5172e5ccf6ec7a4e3d3e9e8272414ad7d3da74a934f4da7b09c9051b534f63ffe41553b0a984f49a2a713d05aa944f41b9a6d2cb89ed2874a27b09c9049b584f6159a5e3d05cb95db2bc7b6a3d05aa92a729c7b0b512d1e5d8f6180209f105a08322414ce49ecad1ec2c9494796a3d8fe69c872947b08010fff990f41502083104fb82fdce87a4fdd05bb5d0f616aa24153d92590f6907a0f3704fc9fa74139a0ef6a41ec398c3ffe67dd0ff18373c1dfe77dd065f93f761a1a6ddcbbeec2d5495ba57e4b3eec7ffcbbba0d1704678277c1afe0cff3eee82d541b9a57e4beeed6874167d5ddda6ee9b77613f256dca6eec7ffc1eea4c252f6e92774d4aa0e0d30ce82efa93bb0d0d0486907741b9a4a9ca0eec24fcb02a534caf6ec7ffc159e601506868393aadbb5add069b82e3c1b9e48dcad6ed4b74e5ba7e9ca56ec3b3414fd72dd84e6829faa5bb639d35ce9b37410520c6728ce5b3763ffe48dd077382e3c123e0d9f06af9fa74bc9a5b9ca46ec7ffcceba0dff078b82b3c1bbe0bdf352a9fa7416aa0acd20ce59d761f92535d05b282f9c189e0e3f3fce9fa72a6bb495d05cb820bc187e7e9d0be982b34efca455d06e683afa8abb2d2b04f5837ac1f8e2826a4aec2004bcba088106409fa74139a0e16af2ec20041bda505d07b28239419ca091d0be99c974159a1fcd2b605c976b32a0b5f33269f934f8bb2d2b05fc85fe419be23b1077782dbc139a0ead0638832c41c9a350f1a0e54176bf3a781536969fe761b9a5b9cafcec20041bda0b552dce830a41452092917659a672b73b719d250e5ae7610020a8107408b874fd39639d8fff83dd4984a4d9d060682fda9b3b0c0d0fff82b3c1bbe40f5352a5e676123e514caccec2fe4d33b0b550fe69f932e33b0acd3f4e54676149e6d34b0ced6054c299419dbc949f932fd3b1fff2a4e82d54853a5a9d041885fdcafca629d052b56a76953a09c93d9252a76d4aa6d2d361298a761dea5c2ca14ec20043ffe0f0105d383c5c172e562caa4ec7ffce63a0ba7063383b9c17ce0d17078b82a5c172e1fe7261285f4c3f9a0f75332682724134e0fc932aa9449417f226ad070b5cc7613e21fff27709b4d4e43a491d058483c242fee0a0f15c8827247652)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124)) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 25, 33, 41, 65, 87, 90, 113, 120, 152, 168, 193, 207, 212, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 12 ||| neg 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 25 ||| 2 ^ 33 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 212 ||| 2 ^ 249).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h33 : (2 ^ 33 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h25, h33, h41, h65, h87, h90, h113, h120, h152, h168, h193, h207, h212, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b12 b16 b20 b32 b43 b45 b56 b60 b76 b84 b96 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x418381a0c0d02060406800361ff40ff503fa86fd02fd701fa0efe837f40bf813fa0ef581bd02bd405ea1cf40cf5e04f408f50fba83dd01dd436eb00fe05ba80dd43ae83dfb835d015d412ea0174067583bf069d414ea02741c75f063a023a821d400e83f6a0fb581ed06ed4176a06fc0db5c0b68136a01b50f5a075ac0d68356a0ab5015a0d7ef0e5a057e812d41168016a1f3583cd00bf439fa07340cfdc366809fa08fd007e059ac3ef8066a1d35069a07befc0a680efa0935009a0dbe838d606340b7d051a808d070d701be021a875f410681afb001a02be825f43fa81fabc02f80faa1bd505ea01ea877560dd405d504ea807507b57076a036a86b543cf839ab066a026a8235401a83eabe0f5407550daa82d500d541cfb0eaa06aa815540cf812ab8055079541caa06541a5582950095438aa0c540455e0854005503ca86e502e54072b0eca06ca816541328032b87a503a540d2a1a940a9580a50725434fa0c940a7dfc0928112a00950f8a078a81c561b140b15018a874501457048a008a878541c280c2b050a010a870541828082bc1028002a1fe507f203f286f960be403e50ef283790179704f200f287b941dc815cb01720e728339404f809cbe08e400e50e3e87d903d940ecb0db205b2831f406c83acb83590159412ca01641e6583990199434ca0a640265e047c087d0e328319001f43f7b07de02328219400c83f4b83e901e94374a0ba403a58769036940b4a09a407bdf806906ef4177a1ea403bd0edec1b781d4a05bd03520d52e09bc0aa5015287290329604a408a500de802907c9783c901c94364a1ebc0b250192c3a481a4a0525075e0492e012406bd0f128389018960a2402250e1286af03097c0848104a00250fe207e281f160abc1bc505e280f10771706e202e280af41388397b00e20f6283b140d88358bc1978097a0ac501620e628331604c408c5006287d103d1703a20da282d1406883a8b06a2045e815141288028bfc3c88017a0e450f9e0322869160a4402450e228311011170422002287e141e781f0a078586e102e14070a1d840d85e073c058504c2806106cf43d0b059e019e83a143a780d0b86a102a14050a1c840c85812102214010a1f040d3df07820382814f43608160a03058741034140a0a09040105c12783c0a0e050302009ec1408040a1c050f1e0602f0202071e818f41008000a1ff983fe01fe437f20bf803f9c3bf01bf205f904fc00fcc3df0347a0ef9037c051efc35f015f2023d0e1e017c873e60cf80c3d021e813e023e7041e007c87de41ef00ef30dbc05bc80de43af0007bc3fb81fba07dd0dee05ee80f761ddc0ddd02ee815e025e704ee00bc879e41cf003bb0f6e033c869e414f004f3e1c780c79023c821e03b7400f30fdc07dc81ee43770177380ee01b7435ba1db80add80b7073741b720cdc05b9e09b801b90f5c83ae01ae43573055c026e80ae411b839738037032e409721f5c0f5d81d7022e436ba00b81f39fc1e700e721b39059c019c874e60d380539049c804e078e7071c031c868e4147004730e1c061c810e410700073c3fb01fb207d90dec05ec80f661dd80dd902ec82d700d7704ec00ec87b643ab81db3036c0d6c82b6405b039b3e0cd804d9046c8036035743eb302ae07ac81d6436b016b380d60756412ba0d58015d8156025643cba0e5c065de01581e59072c81960696414b3012c0e2c8697418b014bb81160097410b200581c5d87e603e640f321b980b99f80e6076641b3205980999062ec03303d320e99022e054ce085c02990e4c832601266089800990f8c83c601c6786c602c6400ba03181d190fcec1f380f3a1b9d05ce01cee0d181d9d06ce81460246601181e19070c818602867c043038320c19020c040c80066059c1fe904ce83fa01fa70df405f480fa43bd01bd302f404f4807a43dd01dd3c03380dd21ae905740174873a61e9c0ce90274823a003a70fb407b481da436d016d301b40eb4835a41d380ad3fe069c096900b4879a06a741cd303340d34829a404d038d382a700a74393a0c680c9d0234c10d0093a00690fd407d4f03d40dd482ea407503b52089d802707c741b5205a80f1dc03500e3a1b1d058e018ec3d503a3a0d1d0754028ef81aa06aa4155202a81ca90654c12380952011d0f0e070ee061c08a9005487ca03ca607281b29050e82ca00ca7874a034a4043a052809290094c3c501c52062905140114e1c280c290214820a000a61fc80fc903e486f207077e0bc803c90ee48372017241393060e00e487b241d900d9386b202b24083a02c81cc9833201324119200c8081de1f480f490da482d200d24003b0ea406a48152412903fdb83fb005243c920e48064986920292404921c480c49f02240424801243f101f12078986e202e24071207ec1d89c37d81b12058904c405f6c031007da1ded0f4406f6f07440344817b4351015120289827b07224191204880889c03d801121f0907840384c3dd81dda06ed0d840584fe1aec03090e8483420142415db04840084878241c100c1382820082438120c0802ed873b01024101200081ff1e0ff007f10df882fc00fc43be306f802f8827c419d803e387bc03bc409da06f01af182bc00bc411da0cf004f1f0478007887dc41ee00ee200ed86dc02dc406e21d701f6dc1ae00ae2097100b80f38c1ce00ce21a7105380138f0e380638811c410e000e20f6d87ec03ec40f62076c1b6dc076016da05b101b600d8c3ad83d620eb103580d58fc156005621cb106b60658815b604b008b1005887cc03cc703980d9882cc406603a63069804b6805b40a603cdbc126002621e3107180736818c60a3002310e18830c010c70418001887f441fa00fa30de8033682f4434d807a3e0a6c1dd106e881740274403a30f680768809b40da038db86b4031b415a2046c02d1821b001b43f5a1cd00fade07ac1bad066882eb00eb409a304680068876b43ea01ea3836b016b4135a01ac1ead83ab01ab40ea21b500b51fe1aac03510ea883540154412a300a80f288394415580ca386940294404a21c500c5180ab072b408a208500051e1f900f910656812b022b4015b0f9603c883cb437200e5b86cb02e4407221d900d91816402cb413220190032df0e960696814b41258025a1e2d87a4038b40c5a0e900691c3520152202910e480648c09201122009105160f88f0788038886c4416200622022d8744034440a2209100111c3c201c22061105080e16c042038220c2d02160608fc1058005a04110408000887f860fe007e10df087f302f8701f007e6877841bc00bc304f000f087b841dc00f9bc0dc0379a08e100700fb083d8607601b6105e680f30773706e602e68273403983d9b076605b080d843ac01ac3e05600961036686b302b34059b0e66066681334119802c38798039840cc21a6000cd8298009843e9a1c600c61e0460086107a6801801d343f4307d00da681e841698374382e800d343a9a03a00d4d8153025340b4209a001a1fc3d401d4206a10d500550805361e4c02a1072687280328702500450802843e401e430390032686c8434981643c1498049a03210e90069081486092001210f10838801887051001108713438401843021006268113410981043e004c1f8d001083e301e343f8307e003e086f041780078386e3077041b820b8c038d8763036340b1a098c05c1e09c0018d0f4683a3007043d830346076081b043580351b82a300a34391a0c8c0ac1812302234011a1f0c0f0df81c300b0439820cc004c10460c01803e820f4103a00d86e0b0c1b4105a080d0075060d40054104a080500790783900190434820a4002410e20c1880061a044104200020e1f800f8103c0874306e060b8003810686814307607c1b000b02098100c00f4082436010c1e0d074081a006a070540014087204190009030440004087c041e000e03c3600160203010e80068081406090001010f00838001807070605008080438000c1b050606008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b1360831e279931ef3052d4b3263e121793045282a943f7128c98400827042d82170915a8858c26e930c011f30834ec12761f410b4885ac418f61e7b051d85cec162e0d671b3048526171617f30b65835626c930ab10b5887b446ae12a49856887d026493093b0fa0489263de608ca9e24c57c416112c4985f483562689308010b1c8e126198217089424c346c60931ef304c5481261aba1fdd1360856d42b46219105ba4ae262be60ccb06ac48e2611960d589ec4c2ef41ab12d898400832843d4217b89cc4c22843f7129898f5c83252631315e50fe18568c12b617f30fd58325275130a3b063d4aa263ffe15eb050d8307415592c89844485ac418f60a7b051d878ec11f608a7046485874191927098b788212276130c0104448d82414760c7b0b5882ac42d221ed10568823243e820afb1704c34ec127536099e04822224c1315b904ac4e82658020d549504c25ac10161ecb06ac4f02611f61ffb046487a743da20ba89404c58742c513009849485d4240131f09043c87ee42e52175093f8c7bcc2de53bf184c082bc4109133f18f798336a47e31f0906ae85e4c2b061d8305c1822dc149e17ef0ad18296c3cb61ef305f985e2c10561d8b058485c242ce208490694824a418f130f184c087bc418e2084897b8c234c101609da93b8c31ec14f60a3b0f1d85c1c150e23a096b8c7e342e19357184c8823224ae315e50fe18568c18f20a5b1f38c7bcc10552e718411823342f4526718aec85d6274e31ef104244a9c63f8608d29938c22243f261f270453828ec3c7608fb0ffd82c5c3cce3b811600859742c3a0a1d04648c084106523b185f985c6a7b631d8b05f985eaa6b630b5d16908288c7ea129b185848262c3b161ef305f98346c4d630cdb0f2d8a08255630b5d04be8c2c245631ecd058487dd469630b8b0bf9879aa71630b091458cbd443cb530b18ebe87aca41630b5d06aa8acc42c460b4d0f01823e256630c0105ae87e4c197a2e3104198f7442eca0d35046c87d0418c20d789718c30043c460b4d0f398298412da0c749118c7bcc2de609809618c78642c3208e49218c202c3d1538318461858642e7130318400877cc15962fd193e0826026fa31fed05e449f463d9a37511ea887dd267a3159905e248f463d9a29d09ee8c7e4c143a0ab30646497461a361fdc9ce8c320c53a33d411a608cb047da3088b0f4587bcc10160d1b066d8356c504122d18fee8f3463de60d1a9668c20043be61d8b04c0857c41a1130d19ba88ad442e113f518501879ca5ea30bf30ec54dd463d9a0a3093a8c288c3ce53b5185188ad465aa21d8a99a8cd544119523518bf985b2a7aa3166b16a8c2fcc151535518f79822aa4aa31f9306918f48252a30cc30f594c5461596095890a8c79ec5c22173b050e899461ace095c9d28c2574143a20909928c2d743bfa15fd0f394b1463b420ab09a28c7e4c11f61efb051d822ec2d8e1667064b8355412ba1e5d050e8b382672308890ed48d3841aaa0a1d0ee38257411760b6698c8c5dd443231e5b05f9859aa5d231e9d05d44da463fba16430fd14ea4615960bf30f2d4ca46790208c89148c232411f61efb051d822ec2cce0c970f2e882462d3a08329f88c24fc2b22166e9b88c22243f260afb04e38259c3e2e3e610464879743b52099d06aa8c4462d6608329088c34ec7c2309c706aa4b84611121f93063d879ec1476173b047d82c5c1ace08c90419826743cb928118bba8c04612b2201184b58202c3d952fe1860a820ca6fc30c0105ae82b543daa093f0b0e825747942170c9af0c22243f26376104ae87974143a34e10464823ec3df60a3b045d85b1c192e0d551670c59cc106534e1844487e4c133a1da9041983554162e0a3b0b634dd8676c2088893b0c267410653b618b338359c16ce0a3b0b9d822ec11f61e7b0ee382324196209a906aa4f98612ce1f171b30cb00412b9266185ae8239c122e0cbd0ac9877f417252c6185bc8321c48c30a3b0f434e1861112167b057d8e80419613fa186228791c1a8e0a3b069d85c1c2d0e23a1866c834e27b431f09064a834a42c1125a184008260453430ca105184c68614761ffb05d44fa8617aa0c0c9750c20043e120ae10b70820c2554317931b408db043f453ca19de08229a59431f090bc98234c19b609db0f798202c2b360a4b0ba189c862c2208489d90c5c6c17e616da9990c2c5c147616669e90c5ccc2d852d218b4e8288c16992521866d8e4863de6292184658256262430d5d0bc985bcc644234c09b10c35742f26178b1ea08c8863de615830ec18e40258430b5d043e879f4172538218af287ee25043368111e04c086142a0ba89010c200468021f0897e0c5ae43cb137c18f6c85d624f831f1904ac4ef063c761e6695e0c28ec67830c3b0fa048f061aba179314e08760c4d823e8104694a7061aba17930ed185e8c2b0636c185b98234a4d830d5d0bc98760c788132c184008ad0413020a5105184d3061aba17930b79877cc3fe61ef305f98202c14b616db044d8990256831f091ac08b60410913d4186ae85e4c2f16084b052587bcc17e6080b052d85c6c13b626419b408234c16e63e810bd18f10617861fdc9620c7c243ffe16df04244e1063d3a08c89420c58c415820d589020c22743cb93f818f2e825746f031e9d0b0e82322770308890fd4831a4119123818f848e6042f252d818f28828c26b031fe10b184960658021e5c9cc0c5d4c109129818f8485e4c2f1208d29f40c2dcc14861fa29b40c35cc3f8617a29d40c30d43ee92a818f7985faa650315f30b2d48a062eb21fb89e40c28ec11f52c818fee8d2061302089b1c40c202c3fe528818b2187fd26103082904ae482063e2e2c011780c59ec15f609671d80c5ac4156208890f2e825742b520c2904644940614760c3a9c80c296c3b4529018fd287f14192921018b7c85ee27c0315e50fe1829e26c030afb05588e8063da208c89500c232411a21f409100c790c12713c018f7c830e2580330010fc94d006130208490ef982fcc109530018fb9833cc1065) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b15067685e4c3f2638e5049f8dc54632a1e290f6887a743c9a16a70f538269c14761e3b0b9d831ec12f616070f238599c2e2e1f970f9887dc412321e5d0b2e85f84188a17ed050e8324c106609b30f398234c13860c6513624c656111208c9047d833ec59720a3b0f1d85bb412f616070f2385dec1a0e1f470fb882464181217991f8ac311419260bc49b8ac2224189233149d8ac5e4c1ae636c0998ac5e4c3f2638e5049f826442c3a37e1183c85bb43e4e08a70553828ec3c76173b05bd8241c2e8e0b17053d8799c132e0c090bcc87cc42cba0bc5042882c7417c60c930f09820cc18661eb304698310c6dc925e5866d85b6c3de60bf304658c0c43dd20d589b72c57943f86257118c48ca143f6609d90b6c8a6143de617da9c72c2b3416863ef89872ca5e42c7e09f906768320c3c4a2b649db2c784c3ce52b658bc98c9941ae60b7304698336c13b61ef304058262c14963e658b848e99416113665844488a443f253a658f848a9962ce23a709932c22246ef22ef904288a29417ca2ba504648b0642b8e3bb90b9d85db43cf624390b584ae963f260d23047d833ec3df60a3b0f1d822ec2d8e1ee70b0b85dec3e8e0c9706aa8359410661e131c52830242b8a09850f418264a714b16ed14dc4a29611121f93069187bbc490a08c9047d833ec3df60a3b0f1d822ec2f760c7b04bd8791c2d8e1f270b338579c2ef61f470f538205c172e0c970b5885f845e8a1da5054a879941aca166f0fc8820cc2d8609b30f0985a74161a1e730f2e85fb41386176d0b7683024178a0b19136282794192a34a9053c49b163e121793153c8234c1a8615a3052d8796c3de60bf30bc58762c10923f458b3885c225e8b1f0906918355419ca1fe511348248c18661ee30b2682c7419da32851c2282b647e220acd1b1082124536215f11c9485f5418e22c458fba8d116696217089222c5fcc171538458f8485e4c2cde1f91050e82c3418861f71062282ba4530a1ef30bc58336c109208d304328c622530b098b05e5824e410ca0b090b8489a162be2097110104aa16179609389942c7bc41952094b1642c7bcc13160b089242c7c242f260cc904b28f0142d6209910f48824fc2cde0b43056687e8c6c420a5b0f2d8256c10921ef305f985fcc13ca0cdb056587eac192a0c6504698fca44ae13c058fc9831ec14f61e7b051d878ec2e760b17045385a5c2b8e0d6706aa87f9410661e1d0f718257460f21eb30bb6824fc18860acd1f7cc775447912ef984448348c15620c7b0f3d828ec2e7608fb0b5387f9c2b8e08c904b28355417ca1fe50491825326ef308890bf287b4415620c7b051d87fec2d4e0b171b1c87aa43c99297984f6881e262f316b504c0485e6119216d105584b9e651d21e7a9b3cc348c114e1de7176c4a9e63e120cdb04ed87bcc1016164b0525821242ce20bc8983cc26442e1920799040833d45f730d3b04934dee617f22c1905584eee62d8e15c70ee3828ec2e7608bb047d879ec16ce3b0094dcc7e4c11f61efb051d822ec2d8e1667064b835543cba0d65064e820ca59730d23047d87bec147608bb0b3387b9c2c2e0c970f2e825743d062338959cc2d0c3f4533399d288797246731f9305c98764c3e660c7304194e4e63de60bf3066d8796c11a60d430fd14d8e63f260ab105d4879ec133a173b04198571c1aca0d54921cc5f843d2209910b37824fc3df20b430566877543f460a5b0b2d8796c3de615f305f9835ac3ed6166b0606879d4196a09f4976cc5b0c161936d9845d8339a4db320190fa04eb6618020889061d823ec79b31f4106488232269b30a3b0f23493661802163b04a387d0414420c210bc24bd6611120b5d0f4a82e542ff23609051d85eec2cce0a970fc8882641a7615bb04638239c77320cbd1a2c85c5c192e1e3b045d8201c3df637189a2cc22243f263e990464833ec3c761ea71ecc859744f33339910484ee66173208750f304ce662bc61f430f594f66618021f930ece82434143a0d4d0f268a26410653e99860087e4c3d3a165d05d482434143a0a07041985cec134e0d4d0f268a26610e6166105e24826611120afb06038dc665d2208c8938cc7e4c2c52165d0fb28824246331e19069a82c825a330b5d0fc9832f45c321d9d050e820cc2e261e72970cc30042cba1f8d0b86822341a42255106224f0663c3a0832960cc22242da20be50464825941aa9301996d48357240330889061d824ec14760d3b063d8d80257d30a1d04194cfa610020d5d0bc9820ac1a361fdd136082e0c73120c7890f4c35742f2615830ec18568a4dd32c4904c04eba617e60aca9574c7c7414d932e998c887e8a45d31ef31e74c262c2e112ce98fa0830ec14761dbb0bb04a3a62e760d669874c7ffc3cb60d5b05f98202c2cd61eeb11b44ada62c3a215099b4c7bf44011236985ba827327ad30c01058b87c5c14760d3b063d824ec2d623e698b4887d025cd30801055087c8442013a6984ae8cc84106532698b4e8797244d308890fc985f943fca08c9041987bec11760c969034c28ec162d3fa98bc98272c19b617591dd4c350c11a52ba985f98c0c2675309390ad18f6a6650217ca96d4cbb243fba15a31e648346a53531f2104c04c6a64292170890d4c2fcc79513ea98f238251c14761e3b047d82c5c3d8e3b811d044f2a615960d589654c7acc106534a99f38876aa4953081906ac4e2a6751216b09454c212413ca0c949054ce9c416113f298b6c835625e532609064a4dca63e121e5b06ad82fcc10161d8b0f4585c24159216309294c5fcc3f55392984008c484130131298be6828fa42530c3b049d828ec1a7616670f8b896025453175910804c8a62f6a0cf49114c58c478531f6b0af98322a6853080b06ad490a648620d5a9c14c7ffc105a1fcd0fdf480a63ffe0a370f1685cda6f9338410b2e49f262c0a08449de4c7bcc47112bc985668590c47931f751ee4c86443f452dc98af987daa6b9308cd1738886443ee929c98bdc87ee4104617509f64c804416e92ec98bc987f0c4d823b2104694ab261056) (ReplayFast.packedGroup 6 0x1d930b0b828ec3b4e17a714fe8bd3269470d230f1187fe271470c0105ae877e419b23a03045c832f418320ce70fa0822ec3e752323860082d743ed20ce9143a89ff43c8d2923860082d743f2628230bb487da419d22efd069d8259c3e2e0a5d1dfe828ec3c8e39fd0fc24a08e18021f931b618585c3c2e0917051d878ec1a760c3b058b857ec128e09670fa0829742ee235fd0b144870e180216c71f0187b1a6d871f930be68f30c2b261d930f718dd0a79870b5d06918344c7f060cbd0f7185d9c17260a3b0f7387a0a6e872943069d8259c3e2e2091052e48d0e19963d438af985f2a5a87095904698cfc4119539438445858c252870b5d0fc987dec118e0ba70fd38239c125a0cbd0bfe82ff4178a0c0906b68327410660b17051d8599c43f93f8385ae87e4c3c260d130419832f43e2e2383869d8239a7b070b5d041e858f413c63e830ac98784c653a2c829f41c30042c2e1e17051d878ec187609470fa085dc476b92c83860082d743f260b931610859f45a061f410bb8831143c8e0d47051d834ec162e1e9716544b40e3f260c3b049d828ec1a760a970f8b8b2a27c070a3b0f1d830ec2bf623fc9d01c300411121f9306918587418521e1d05ce820cc15863251045c8764c18322bc10b0b49ff614763bfd8ba38f1d4162609c491fec7d042ee21d910b144d7f6144225fd86228e7f63dc6209094fec2e74125a0d6c90fec227414b93efd8ee6834ba5dfb1f7b046387b14138a0b1306044cbf61802088905ae8f9d418020b5d160e8db7416aa0ad50b6a87b543fae0a8f06178257c157e15bf051e824f42eee15f91d3e85b343d9a093f0b1f8587419ea2fb91f304e9f67f7a166f17ee824fc2c3a3e6104ae834ec3cce09170f1d8d4f46cf13fbd9cde8245c1a2e0d3b0b9d8271c1a4e0d55067a877e42c7e39d10f774e6f63f26323d131e828ec16f609070ba382c5c6a7a08330f098764c4e7a0cf50493834ec138e096706aa879743bf20c9d0bcc8fd324e7b0d230f418a74413ce1eef069d877e47c21353d869187b8c3c3a0b931f30834ec124e09e7067a87a0a4c7b16c706aa877e45db9323d8fc98340c19061d9305c9858fc3c261ee3047a820cc40d2162697eec357416861e110b188222c3d161ef304058346c19b60d5b1d8a82e8c3f461f7d1f6ec220c3fb92edd94e887bba6dbb0c0104448ce743c26265d0b0e830a410522b5d04f18564c756a1e17051d878ec187609470fa08ed763c320c4495aecf9741a76252c91aec566419f13d5d85a1878446abb22290b064957616861643040c878941ab1215d9d8a87e8a7cbb0b5d04738e2b41979265d85ae8f98412ba0d3b0b3387dec118e08e7048b828ec2b261d930ecb8278c197a17fd192882f14193a0c0899cec7e4c4e3a329d1f30825747c3a0d3b0b338799c13c60917051d878ec58420b170b4b8b2a2653b0b5d0fc98787410660b170f8b828ec1a761e470b0b8239c197a09e311fa49c7611120b5d0fc9820f41a263e1d0b0e830a43c3a082904198e2b4423b0d3b0f8b4f8763f263e6104ae834ec2cce2661051d87b8c162e0832960ec30043f263335145a8bed448ea0d1317568f98412ba0d3b0b33824ec4cc20a3b0fa087b8c162e08331cf6c5dc4192216290afd878ec3cce36ed8b4e859724ddb0c010fc98348c78da0d3b049d8351c11ce1f410bb8832442c5209fb0afd82fec2ff60a3b0f1d85cec11760b170ecb829ec3cce0aa70bf38565c10661f310b58825742cba1ee30f59829342ff22d190f614f1b618021f930691877ec138e0ca705f387c5c3d2e3e6106aa820cc13da17f90f7187acc3d860991183c858a42ee21f410b9a830ec7d5b0a3b05e34bab611121f930b0e830a43c3a08291c968e2b41a7634ad8f8b894b4106538ad860082d74127616bb046387f1c122e26610fa08764c2ffa0a8304e282cd42b0a0b209296c259c64d1392d860087e4c13da16ed0ece8bd3414760cbb05e38585c166a2fcd059087d042c76093b0f1d834ec172e1f1713a8820ca5f9b0b5d0fc98fb34106617170f8b878ec1a76177b0fa38cb341812158505e285ff413253ecd96668264c2b0a32cd069d85e5c4ea132cd8fbd8231c181215c49666c2d742ffa32510bcb834ec3ef608c71fa6c302417892f4d85ae87e4c16f61747058b8765c18120bc504198300c3ce5254d860082d743f26257504f685bb43c5e398d051d830ec16f609070ba385d9c162e3ad90fa083024197a17710f0c8278c188a0d471f54834ec17f21dfb0bcc858a4178a1e1d12c6c784c1065398d86008222416ba1f93063d827ec3c8e16c70b338585c152e0d550bfc82fe43cde09ef0f128cbd4197a0abd04f188fd42cba300d062285dc42f921f410f98824ec10a20d3b0f8b85a7410660c330f598bb241886260d95068979476292a0d8bc98c0642b460899052d87bcc10560cdb1f008234a601b0c0105ae87e4c3c32167d0abe87d0413261eb31b7a48fd61802088905ae87e4c3c3a08290622878642cfa1f4104c98dbd612761e131d7ac34ec3e2e0832997ac30043f261f6704738339c3c760d3b045d85dec1a0e1f470f8b87cec181217990fa082f142ee20c910f098f0642c51257586008222416ba28b5123a8f9d63ed20ce90ed68f1d414761e470b338c20450e93c7585bd85d1c68eb0c090f62491d616ba2fb5065e4a1d618020b5d0bb4833a42f092fb5860082d7413c63ab5051d830ec75b21f410bb887864188a094705a3878ec2e761e170f5d82e4c14fa0b209d5ac222416ba1e470b338585c12ba0b930414859f4188928b58fc985d9c11ce0a3b069d8599c3e2e3e61166a87972666b0c0105ae87e4c3ffe0b55056a85b543daa08bd0feb82a3c185e095f05af87cfc157e16bf0adf876fc3f021641051e824f415e630e5057c87a54172a17f905fc859bc3dde1e251baa858fc13da0cf50b138789c124e0a3b0f1d834ec11f60b170fdd859ec12ce3e610f2e8d35459ab1e1d10484d35611121f930464856a4133a1f310419828743f213755853a8320c4bca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1667054b87c5c3e62165d0fc685a744dda21fb99cc820ca7df70b090b8487bc44d0926fb8f84835742f26178b066d85f6c10923b150f788279416121d8b05f985eac3cb60c9506328234c2e3a1fc30fd98568c2fc61e430fee495ee3e120d5d13758caec3c5e0a7f043f85d7c146e0a3f0b178263c3eee3feb0bfc82fe43cde09ef0f128e6ec6b76254d1b10897942efa08490fee87bc43c860b0914588aa826b770d5d0b818fb7273771f09068d85c6c3de60bf304c58212c415126bb84058226c3fb92abb84058226a657708010f8488fac64763fdb054087e2412ae08b70f5b8215c7fd617f905fc85d5c3eae0c83149d8e8cc18d6166b0f7982fcc4d61293b8bc98346c2e361ef305f98296c2db636811dd48aa82647708010f8487a04136215b105278353c19061e251299834227fb738db040087f3c3cbe09df0bef825dc7fd617f905fc821bc19de0c830f128f3cc18d6096b0f798202c2de61ecb13e08cb6e1ab222db8f748260279b70d5d0bc98560c3b060ba29c6dc20043e120d5d0bc98d16c3bba0a630b31876bc13ee3feb05fc8207c19061e251e2d8c0c417e6084b042487bc41612098b0f7985bcc2fd6098104da831b278b70971041a8b11268b708010f8483574673617550faa825d418d61e6b0f7985fcc3c4a2eea99cdc7c241aba17931f8d821242f16084b052587bcc17e6080b06358296c2e3609db164d8760c12a60c8314e04b26e1aba2c331d8a87dd42eea1fa30ade8f0ca7e371ef1118d8ac6c3de6098b19954ac6e1a360cdb188d48c6e1aba17930ac18760c19061e251c588768a62372c331d8a835743c4a0b090ec582e2c17e617f30f2d85b2c3cd61fa304ac835642eea1efd100dc76f43fb93feb86aa85b1c2b8e0a3b0b9d8eb643cf616b091f5c20043e120d5d0f34825a43cae1df705e78c3aa43d71ef30bf98bbae2f160b8b105449bae10020d5d1ab58feac3cd209690f2b877dc179e162f0f848c3ae76d608490bc587bcc11961e25052c4edae3de20c830f2c878947ad716cb122282c226ad708010f84835742eaa1f55066a85f5c191e1e5f051f825d418d6166b0f7982fcc2f1617eb05458212414621ef10f9487eb27f571f091195878bc2ebe0a3704c7892ac3de616f30bc5821243de23eab054582fcc3b16332a9f55c20042c620a3116c08314413de09810408830443cde22f305df492ae1002088b04c5858c45656332b0af88808419821e250b844acae3de2332b8f1282c22465708010f84835742f263f4b06318298c2cc617530f5b8353c18a637cb044582a2c3de60bf30b7985e2c2fd61d8b042487bc43c120c6d04b88bf2e136a09809be5c20043e1237510b188d32c3de609eb060d8862c4d9609811010827cc12521f290af987fac10d926cb8af8826d418a20c6d11c087fac2be61f8a9a65c7c242f1617eb0424824a43e52086c9fa5c20043e1239f312a5826c42b620a4f0f048cccc5a97098b1e688b0ca4a97228b0f8182c0c55162c33068d82c6c11361ef30af98202c111609eb060d82d6c3fd6091b046d87fcc10021f090bc987ffc55e61d890b298354c15c60c131ba8858c4431609810af8826d42ca22ae890c5c20043ffe0c110b608330475170c1d0ad64aa2e2f261f53157948a2e536608010f84835742f261fff1579876242ca60d531e79831ac14d6166b0f3587bcc2be60bf30bf985bcc2fd61e1b0fad857ac1436175b05458796c171616311ba88bfcc13020c110b6083304183a17090ad687c5415c609bd0fd14bfce1aba1fff0af8826d42ca20b090f8e87c5414da17a3047e8304a73e708b717508222c15161ef305f98346c2cd62c331d194abce190629b3187948bce3bf230b29e79c20043eea17751d19820d4136a34809879c200452e61ef30445831ac6ea216310fba85dd4194216c104c087fcc1016089b1d194a5ce3e120d5d0b7985e2c1a360cdb04248ec546f660a8b0f458af4c17e6080b0b358356c3eea17750bd18fece2b7a0cfd0fee4dece10021f091ba8858c418a2092904c085b0419821f751a588782253670d5d0bc98560c3b061da3052d8796c1ab61ef305f98202c2de6166b0f4587dd42eea083512d04c2ce2c3a20b390e1835527e67083504c04bcce1906362118908768c485232c09999c20043e1209b10ad8878244a67098b05c587bcc2fe60d1b0f358e8ca5c6729d114a98b0ca4c671dcd05df4e8ce1aba1f750bba87f5478671eb50fee4b0ce1aba1f03058187f7270670b430f08858c42c723d4306454bf4e18a208489be9c2ddc3c7e1e110b184af4e11161e8b0f798202c19b60d5b10ae4974e3dc61eb29ce9ccbf42e9a09f9060082d7472c60b550b6a82754117a1fd70547830bc12be0abf0adf828f4127a325311a9859ba7ea70c8305768dd4e3baa38e50fba8ec5467e20c6a91a9c20b46aa53d5386358b54e3de6178a9aa9c5ddc5fba1dcd049f4a54e1a36171b044d87bcc17e6080b04458212c3fe632c09929c7e4c1a4639930f098ce4c1aaa16c704e3828ec1a760b1704f38245c10661ee312b182e4a672717f90efc85ddc3dde39d112c9c5f342c7d399384448f84c2c3a0c290f0e82e7476260d2306aa85b1c3d8e09c7051d878ec1a7617a705438779c122e0d6d05618564c659a1585065c4ec4e3bf221130ec98585c14760b7b048385d1c2f4e179906b68fd3242270d031eb14f84e5fc61617048b828ec1a760b7b048385d1c138e096706aa829743bf2179905e28227418113fe397a8858225fc715930ec987b8c1a061f930691878947ac60d550b6387b1c138e1dc7051d878ec1a7608bb05bd85d1c162e15fb04f382d9c10661e83052e878b4193a177706048cb34178a1d85058c858a412b217e119b1c2b2c5aa216309eb1c5fe42eee17cd139e4958e2f9a1e829cb1c22243f260d231ec18a48c2c3a0c290f0e820a4173a23231fc18f9741a761f070b4387e1c138e0be70f8b85e5c1aaa0ac30419879cc71460b5d1751832f42ece0a3b0f738585c3b260d231a51878b43d052ea385ae8c9441006) (ReplayFast.packedGroup 6 0x305f8b388d11240bf08011acf8207c2ce217091dcfc262c17161ef30bf985bcc2d962fd09acfc8a7c2ce2170904c58762c17161ef305f985fcc1a360cdb0f2d879ac5935229f8bf788c6c2be239289a4fc29fc10fe175f051b828fc2c5e098f0fbb82fe42ff21e25158fc27bc3cde231f968f8f47e5dde35ba968fcbbbc518e3f4510034e47e16ba1f9305e88abbc14fe087f0baf828dc147e162f04c7878945dde35bb19f785b34708e0bbf0b3885a742e12083314638ce6413de370f065e4cfbe6bde09ef1c948a31c789135ef85ae87e4c3bf2370f14c7832f44f320bbe9777c346c737626ef8f79859c479d12aef8f668f3ba65df1ef305088e50a79df0c8312774b3be5aa20aca9a77c2844109124ef8fc98348c3c4a3a6f0ffc82b641832336f0b84821c44bf92b6f85648224266df080106ae8562c171615f30bf982d2c2d961e6b04ac835643eea09690bde8206274df080106ae82d741572370f065e8278c3c320c45043885c2461a2098b05c587bcc2fe6174b0b65879ac12b2177504b4822843dfa1e989cd7c7e4c2fda362f147b82f446a5e0833050e89a3c2afe0b7f0f1f824bc11be1d8f05df878dc3bf20aed0f668320c12de30f30432828442ce2163105e48322c2be61e4a9a97c2d743c263e2f0b7687674181232b69f17c79744f6e1d929b17c7e4c1a461df50afa8347419a60c330f71832cc6f1e0bd105fc85fe4699e159305c98998416260d13068182af44e1e092304a682144799e0a7f043f85d7c146e0a3f0b178263c3cde09ef1764878941686260c9e67c2b343c4a2d4e9a67c2d742dda0c0917a78264c178a17fd0bcc4bd3e18020b5d068982a4c197a1e1906228248416f92d4f840087c241aba26610f0c833b465760c45054485a2410e2170904c582e2c3de617f30b7985b2c3cd609590fba85dd412d2175517c7c7a841301378f9347877e44b1e1f770b7b827dc12ee0c7705668fd4a4b1f16cd19478a63e14fe087f0baf828fc2c5e2fdd0f3749a3e3f261ee306598943a651f1f9306418d83c2dda1d9d068e87b8c1966250f138788c3a7e1f17091787c91142d95370f86898cf424e1f0b5d063a8344c17fa09929187c59343cf21e4c9687c20046bee0d5c9287c30041a460cd90ffc8306411720c2106224d83e18021f930f2e88ce44f6e08330f71832cc2b26266105898344c3c320c750622821c4184233f70efc83364117133f784008357419da29f71afbc79a41ad2383304674a7de3c4a30d10b84821442b161d8b05c5825342be60bf30bf98270c16961e5b0b65895743b4528f7951b85e4c3f260c8312db87974163a233913db820cc18661ee3050e8564c4cc2157f05bf878fc125e08df0ec7878dc11ee0be3055e8789417f217f90af7825bc4bca303117648ec5411a60bf30af2820ec3f6527b785ae8784c193a159306048278c178a17fd065e496de16ba1f930bb685bb43b3a0c091a5b823dc143a08330f098cade3ce60bc50601859e42f3134b78bc982fe42ff23a370af7855fc16fe1e3f04978237c3b1e1e3704b7834743c4a0c3312f28c0c4762a08d305f9857942f560c9504328e6ec400d3a379ceb87e4a546f1f9305df87ddc143a0bf904198d9943c2616ed0ece8302443ad3fd785ae827b412ba1e5d119c8af5e15061683065e48f5e2d2236d70f984b75e2d3a21fb065e4975e13c60cbc9cebc287410661e1310ebc79cc178a0a230bcc4db5e18021f930b2e85a743f1a08330b868ce6412422e18926bc28746cc938d7860082d743f2617690fb4833a43f0a09c50f718963256af0cc91ce9827e42eda09ed0b768855c4af53957864a8568c18ca2a7090abced1c3d9a0acd11f58320c3c4a2117055c8945c60ae0b7704fb825dc176e085715934c15e7fd617f915cb8587416fe1e3f0f1b8ea5a572f08010f8483574552e36971d4b85d543eaa0c8f0f2f82dd418d621eb0f354da5e1802229705bf4ea5e592e2fa6954bc30043c6e22979df382644664d2c97840087c241aba09b10ad88293c101e0d0904c582e2c3de617f3068d85b2c12b20d59044c8d45e13d21fdc928bc255c17ee0a2f0ed78be9a422f0c0105ae8d05c3ed20ce9043b834bc2d9e3bfd05fc826447151341786008a99c14ee08f70b0e8ef9c3e820b911473877e441653be785ae87e4c1876163b049d87cec4a0e0a3b0f1d834ec11760a930b3382a5c2ef61f470f8b8339c2cba0c090b4e82f14106617fd19cc832f251cf0b5d0bb8858a413f615fb0efd82fec14761e3b069d85cec2e0e1e870bb38799c2d760d47055385f9c11b22319170c832f42c46235c9533c30047fd617f905fc857bc2c3a099117fd8cc9a50cf1fcf04bb833bc17f23fea97d3c30043e1217930fc982ae4564e1f25055287f3c12ee08df1ff58587413222ffb0bfc87d0410de08c10bb88e7b46062162905f9827ec2ff60d0b0fe5828ec117617110f1c82c5c2b2e0c4312e9820ca564f1e2518134cc9e3e8217710b14827ec2bf61dfb05fd828ec3c760d3b0b9d85d9c162e1d97053d8799c2d760d47055385f9c3e62165d118c829345a3130278400830041aba39bb1d6385abc3eba0add0b7b88fc42afe0d150b0e826445ff63efb0fa08262c11821ef31b63c5bcc67d209809d63c7c24518e20a91163c5e2c10961ef305f98232c3be627469463c262c17161ef30bf985bcc2d962747998382562768f0d5d0f17829fc10fe175f051b828fc2c5e098f0f128e6ec6b7638470fbb8ffac4a9a17f905fc85df43cde09ef0fee89bec13d23bc89c23c20043e120d5d0b668fbec1316158b0ec582e2c3de615f305f985fcc2de6178b0ba585fac12160a8b0b658212412b20d590f788cc1c710e0981062885a643fa21fdd04f482242710f08010f848357414020ac10f4c87f443dfa16fd0f94829b2660f080106ae822644f823507937487f724a0f0b5d0fc9830ec12761f3b051d834ec117616670b0b82a5c3e2e0ce70b2e85a7410661ee319cc8264c1a260cbc9003c9bec60923efa97fdc7e4c1876093b051d834ec18f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b045d8599c2c2e0afb0f8b8339c7fae08c929f082e7c1992176d06418e6ec758d61918f8490c04fbc2709105fb828bc2d5e1daf043b82fe42ff216cf066782b942e325ca10f748296411960acb0f7982fcc2f160cdb352085eac762a16f1064a82194109170918600822243e820c3b049d87cec14760d3b045d8599c2c2e0afb0f8b8339c7fae08c9257083324aa226481053f82b942e320c833a88d9d8493c1551186ae94f842eda411106418220c2e060a3f043f8e6ec3fb94111a7089a20415ca17192f305384610026ae13c0882564bcc208cb066585b2c3c2a0ae50f79857cc2fe6788139508272c2f960b8b0f7487d6470920c38bc08c35742e320a993c409ca843dd20d5904658332c2d961ef30af985fcc13960d1b0be582e2c3eb21fdd0f218d122e7c3178b042454f863f262129166a8f982fbc31f090bc982294194a1e5f04ef85f7c50ce79e18b8c9f084d3c31df105a2527861aba179305318798c2e8941e1861d824ec42520a3b069d8585c3e2e23391f3051b861802178104609ad82d5c34301297052b86ec020c8304c754b86e1c2788132409ca84fd425ca10f0a87b942dca58e105fc9a3843eed58e184f79a38619065ba104ac5c3861aba1793057285c648ec20a630f31829fc2e8a0c8333b0ce48411554761b000972841906087eb5b0d10848a421e252cc09d5843b1e760106419898413da098ebab0d9584860215ceb2b0db9843d7e159f0f1f9a20415ca17193130827b4147e0c832f30c77c4c9816e61ac308217c14be1e770bcf82fe42ff208ef0fd790984c4c2176d168f58986ca42327ea130c22241a060c8305cf827b43c6a327f0b7a8587465221626ac30dd284f102648139509fa84b9421e150f7285b94b7424fa184ac8d6ec1a361df123d0c7bcc13165520add0c20043e12179304658332c2d961ef30af985fcc2de6178b04e58336c2f960b8b04c0821243eb208d304f88350c2c120ac90f1c5fa8610020d5d064c82a64130216f30ff987bcc101608cb044d8d6eca00172a1a150831dc3bf20a76a150c2fe42ff217aeae50c2004ee0235bb17ff5d2861aba1793057285c648e42770130008220c6b7626c105c1877c43f720c2b0515857cc17e61e2b05559c9028e43080106ae85e4c14c61e630ba2822ac19561ef30af98262c13e6098104f89548611da0b08b290c587449ad45218f8485e4c114a0ca505528275c161e0bcf0f2f8277c2fbe1d890f4f8a19c104a17193e1082d1413e2080104c0827cc2be6170b06158a722f84308ab065587bcc2be608cb058d8d6ec12b144219cff8c9fc2fda08ed2fe052086100209f10b7882604404226ef0b7957f063c4a5981362095b043cee0b770b7b827dc176e1fb71e8f9800414ee1df9063b98704eb820c9904f899302eb83080104c085bcca9821ef30b788592c40421671043295202c38308012760832641a8a54c104c053b0612b21df11eb555b0610020bf90bfc9e304d10278813240823bc159e0a0f1e8f877c4a9820981064c8f5ac12b154c1964285bcac983095911249a902f183080106ae85e4c96821ddd05ee8298c3cc60d4f052f82b942e3217450455832ac3de615f304c5827cc6bfd4b41840087c24ca8216810f40826c42b620a4f3b0083424509235bab2a0d250410be15cf0acf88c7c3f5d494184008357486020ae50b8c949042eaa08d5053782d0cf48266418f79919063be26a40bd20c232ce1020958b520c58ac11567241840282d12a4836001044185c0cc6021df116425b1063e1217930f9282294194a0aa5058782f3c3cbe09df0bef876243d3e0977143385fe42e32086f05a198e046b760b1b0af985c2c18560cab14e48b9a41689638198188256417e608cb0fe5828ac3de60a3916648346c13d226c0acc0d3a04f80169818bc985bcc3be61ef305f9876ac14b616db1d8a8e55a9d0308010f8483204150216e10f70822dc3d6e08570b6b8d6ec17f20b1b0fab857cc2e320ae5061585ee2a9030d1105e45920613ee0bf9040f5e2062dee0bf90bf75a20616ee0bf90b775c20611961dab0bb582964141a1ff505ec8268c19297701840082c6c3e36089b0af985fcc10160cab069587fcc47fd63019b6382002860308010f84835743cd2096906b482da42e021fb7052c82fe411960acf0f7982b941616082b045585ee45392092905a25d80610021f090ad8876c4121e0bb705fc8283c2e320ae504ac8cd4416897c01840087c242dc21ee1042b85b5c17f21f570b8c82b94d003095910809c0067ce208caa800cd45c1ab16001840085c6415ca2fff84ac8232c4fff1ef30b79858ac115623ff84c08201413e20b449affc2c2413e209809cffc5db413da2bbf0f128dbfc5cfe175e9b7fce3fc49fe0caf04d787edc2c5e17f905668dd4c119d24ff92bf89dfa71ff08bf0f5f82ddc147e17f905668dd4c14dd277f94bf822dc3d6e0857051b85fe4159a37530bab495fe131e0acd191d4a5fe5cfe1f7705fc85fe474fd2e7f85668b57a6cff0981064c8256274ff0a7f043f8ac7a64ff08891f30825741a7616670f338291c14761e3b0b02823ec2bf624d9046485dc42c512bbf84f68320c3c4a0a7f043f85d7c146e0a3f0b178263c7a3d21bf860082224148a2b570464823ec19f60afb0b7d87bec14761e3b069d85cec11760c7b064385e1c3c8e16c70f938219c2cce0ae70af38585c152e177b068387d1c184e1ea7040b82e5c127608e7044385c9c192e0d55057c8e35c3e8208c11feb8e6bc12ba165d0bb685bb41812391f1a4f8320c67bd2bdf85668dd4a67bf1e2516af82b3466be2adf1daf89b7c5dbe34df05bb8f57c3c7d2edf84bb8f57c11bd26df842b8f57c3c6d2adf85ae87e4c17f2370f16eb823da69bf30df06a782edc2ff22c96986fc2004773e3f5f8b84859c47df5375f84c58f344518d3b5f853b8f57c2bdd335f8fdb824bc7abf17f911eb4b57e10021f0906ae8caec151216890f448a97c58be1e6906ac859c47e1d2a5f8400835742eaa305f0fba4b17e40be0bf90b7b827dc79e6) (ReplayFast.packedGroup 6 0x97b0f23824ec3e821f71143a5fda62f16084b0f7982fcc1196171b1add835628ed30d43051c5eda61002098110108cbbc2de57369ae549f6a418021f0904449aea4a7521ecd0b6683334d51250290fa082304183268693234827c498d21ef30bc58346c109235bb066482564119216cb047d82bec2fe60a3b069d82e2c3c8e0a470b048581410e21784a634c232cee52088304ac591a6100209812244961a6724216f2b434c20043e120d45064c82604404216f304f987bcc2be6088b04c585c2c2c121f51056487f42d7536da906a294922e7531dc30fee54ea6b3520c99054c91c22fb530c0133e482d72db53080106ae85d54145e6af1064182bb4456159a9a45487bcc2de6178b068d9faa4145e5248bf54c7c246b760959056585b2c17e617f3054582e2c2c620849040087c246b020ac904c0827c42c115ca98600822242d5e17ef22e482dbac95376c90b8c964a48e5266412454c20041aba088b0465858c414b20959056087af4ee530d4b04658206414b147298f6685b34e6525329051797ac2e65316af3d1454ca68c821ef3046582564114635bb058d85c6c2be60bf306158572c45015929856c94cc4145e16af31a49f0843dd20a59046582b2c3de60bf30bc58252c2c566228bd14c21fce262157eb514c584440414a298b6d8ec52e4531ecd0b6697ac2c4530cdb0bd582014762a0c950f8485e4c10ca0c6504248234c2de21e510fa2876cc195150298f379c4c412dd4029844585a2c3de617f3066d87eac762a0c94b3e4c5da411d217810b6790d24199d4bc9a6e487c22e7931f090f058222c3b561fd1064a8272411214dc984e482b24192a3db10b04517263bf279c986aa8faa42d8e0a3b061d823ec108e1f41046485814183217710bc25db2618020b5d34a485da411d20a2f0b5785e042d9e4349066798d243dd2081130648d6ec1a36171b0f7982fcc11160bcb0ae5858c43eb216a30b1c583261aba0d5904658332c3de615f304e58346c2f961f590b1c8f0043c8608650fee82a64cfa16349bf5097282869308890efc835547d521ec7143a878ec2af60a870fb885f241a7169498600939c4d8927cd12924959243e8208c12e5085fbc3bf20b6eab24c222412766a89069d8320c15f667d1066482322a493080106ae85d543eaa52d135785b12610020d5d064c82a64f7e24ff13fc485d543eaa0901066e97ac419061ecd37b85fe2610020c010f84835742f2647090f668333489126a890fa082304130216f304f9877cc3fe61ef30af982fcc1016088b046585aac3b560a5b0b858216c2db6089b06ac8ec543fba0c950ede8568c184608530b328322413921f510fe85aa261876093b0f9d828ec1a7608bb0b638599c2c2e1f170673835547fae6c08a244c200418020d031add8346c11361ef304058262c3fe60981046087d0483c2176d0ef882c228e1308010f849a4246b760d1b0b8d8226c3de60bf304058222c1316084b0ff9858c413020cc10ff089c242c1169098400830041112740904c0823043e820c3b049d87cec14760d3b045d85b1c2cce1617057d87c5c19ce0d551feb82324199273713604c27bc3bf21e6eba04c35742de61df30ff987bcc17e6080b04658296c2db6089b06ac8ec543fba1dbd0fd153fc62afe7131043f8320c3d9a6d70bdf8c5b34b1e26af12ef89f7c42fde0b6f2978821fafbe335bb34f8577c610020d1b044d87bcc1016088b0ff9858c418220980b4f8c20041aba53710b188304413027ef18b79877cc3fe61ef305f98202c14b616db044d8ec546d216af18b77829bc147e52f18efc8355485e316c704e38771c14760d3b045d85d9c162e091705b38ff5ab1e3080106ae8320cdae25b710baa87d5412020cdd37b8c35d414d6096b0af98202c16961ecb125456dc6a6e216310b089cdc615da30f2a9b8c357411162bd30f798590c4ba16d718400835742f2615dd0ac18760c3b460a5b0f2d8356c3de60bf3040585bcc15961e8b3738ca10413014e7186ae85e4c15b25331064c93ec42d9a0b430f08858c411161e8b0f798202c2de60d5b3c388a63c19064eb12238c760c3b4578718400830041aba09ed371887d041182327f04c085fb42eaa355ca7d8c3004111248b1275897ac4fd4208c10f7487d041876093b0f9d828ec1a7608bb0b338585c15f61f1706738ff5c11920bbf0664858747cc2176d17778fbec6b762148af58c28fce2621e3ea758c20041aba0c830f669e2c4fd4217550faa835d418d6166b0f7982fcc19b60a8b0bd58796c762a16310fd1820e4192978b18f748204466c60d58a458c20041aba17930aee8560c3b06157f3898821fc19061ecd0ed18296c3cb61ef305f985bcc159632daa998c35742f267c310aee8560c3b060b832d18855fce262087f064187b3412b23a910ed15c4c61802088904f69b8c43e827ed1193f5b8c616ba1f3b20f0822ec2d060a830673832f2b46308010b6687844706616310f7489ffc11157c31860082224dba21f41061d824ec3e760a3b069d822ec2cce1617057d87c5c19ce3fd7046483324cfa20c8339e885b34531d67d18f8482564c98208cb0b7887bcce7c173d1851f82efc2c3a3e610bb68f47cbcc16dd18400822241aba08c12e5085d543eaa52d1051f827b464fe17ed3968878fcfda3161d0464823ec15f61efb051d834ec117616670b0b8239c192e3fd6b968c5b347ab952d1864187b3460220d74be68c30043e12088906aa8faa42d8e0a3b061d823ec108e1f410464858142ee20cc90bc282ba414b208cb0f7985e2c4e126a40b3a8c30041112445106aa8faa42d8e1ec704e38571c3b8e0a3b0f1d834ec2e7608bb061d823ec108e1767058b857ec122e1e7b05b38232413f24c510fa08ffac2c0a3fd70bb885bdc13ee0977126c87ddc2c521785064185874183208f7063b82bb457bd4c518444821dc50ea17c90b585114615f26850bc28c7ae4b0a309e9051c5a1468dc21e25060082224b302619104878217c14be15cf0f4f8567c3b9e1e770fa082fe41876093b0f9d823bc1476)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd67051d85cec3cf60ab10b5887b4475b147458414920142d615b45860085a44132226d8b9a2c5f8c11a5534586ae8336c2db61ef305f98296c2e367545900d8568aaa8b0d5d0bc98234c19b60adb0b6d87b6c3de615f305f985fcc14b60c2b046d85c6c3b960c13161985bf411fa1fb91be08568a948b0889058b87c5c192e0a3b069d822ec18f6093b0f7d82ac4a00a3a00a222c7c242f260ca506025a1163e121fff0f8e822a4192960458fff85fd418397f85840087c24136215b104845de1643521e5aabc2c5b5c124a0cd6a3c2c563418457b85b6c282602b70b1df106625ae163f260b170ecb93412a70b4b79054e884a2870b2f01170492c12bb0b0a3b1b045b61618e21708a6c2c7bcc2be659850b9585e9414e20884acc2c7c242f1608ab238c82122a30b1f9304e387c5cfd0b710506aa57a1610660a1506aa53a161112345104648205467227cf8bd42d221418015a858b9485ecccff14a858f8485e4c11161dab052d828c42c620c950bd187e8c2e5217b31650512162f26082b066d96012d10b0cdb046952216156216b106688f9a2c10b0cdb1e6485e8afe0b1fa31ed4828e2de0b1ef30af9876ac2b5667058ef2832528e0b1ef30445828c2b60b0cc304195ac1615a23e68a582c300415625f79066887d02860b08150b6883554e9f20ab0a682c79cc10657505847d87bec147608bb0b338325c920969058af98562a920b33390fc95c4162eca0832a882c296c3f4561058f8b8f0647cc17e05851483552bc0b0d3b057d5b8161112167b057d885e2ac0b1e6506aa598161aca0832a302c57cc19957a058af985caab40b0c01063087e8411f17205860082224156216b1066885b4479b16c058bc987e2c149615f30405830ac13b6580584699a0163f863820a402c79ec51d2095ca802c3004105a0ab10b5882b4419221f40a7fcc5e4c192a69790fdc59fe63e12179306a18234c19b609db0f798202c17960a4b04248284410ca0c38a6fcc59ac3ee975f984008296c3cb60d5b0f7982fcc101616f30b3587a2c95f161f984698ec843fb97ef9b37c8336abdf308a105185bbe63cb60bf30b358f3caadf30d1b337cc7bcc18d63cf2bd7cc2604136a1774b57cc774417514af984c09cbe653421774a97cc2ac43ef22461063d5f3e63cba0d5505b3822ec3b8d74f98ae385cec3cf564f98635859ac3de60bf3066d8796c554170f98f5487972a1f31f090bc59e5e43ca20848afbcc2a442d616f798444830ec12760a3b069d831ec15f616b10f488232296f308890fc9824ec42520d3b064e82bec3e2e3e611e0c82322aaf326c10ad1595e610ae17f90bab5e5e61396082b15145a5e63f860a6504695c5e6f8420b44a8bcc25dc2ff2086ea0bcc86fccea20bd10afc959e29cf32abb1add5d9e679a235baab3cc35742f2660b90eee82f7414c61e630ba987adc1a9e1daf052f8309488f21ecd0b66829fce2620b7ea23cdfee43ede4dd90efc8207c15ca171924f08d54491517fb9af5c829fc10020c833c589a6e42c620a310508956e43de608cb04ac8326413027b6904f985bc42dca15f3065587d12ab7308010f8485bcc2f1659b997e982602d3730801044582a2c3de60bf30b7982b2c6cfd5eb984008300413da71313fcc9b8c416fe1f410f0882d0c1182327f0b1885fb411161e8b396887bcc101615d50b79822ac1ab616f504c08340c13e21fa3068a87d12c173683904878217c2b9e16d70f4f8567c3b9e64390f129a4e45fba179f389882e7c19060aed18798dca414221631044582a2c3de60bf3068d8336c15966f58b49cc30043f5e4dd90efc823bc73a20b9f04f69c4c4dc62179f0fa082304c4721ef30445922a45b0216310f8c9a8a2c47308010b798346c130235bb05288c0c45aa20a30b21cc7b342d9a0b9f389885e7ad0731f090bc983094e5b208a506528275c161e0bcf0fe78797c13be4bd90f6685b342ebe7131046f52f66abb2086f26ec877e419de1719245487bccd1314dd986009e724111155d9840093b642c6208110f089fa8411be7c2105a29c4c413e2175f04c08320cb0d14ed9844582a2c3de60bf3068d82b2c6b7678b13f5082562e5b308010f8490d64d7320c81054082b842dc20957045b93d6489b30c313c6cc222c15161e8b0f7982fcc10160d1b066d82b2c1ab66f599d8a91d629eb31ecd0b66828dce2621e36a3acc35746b760d5915e985e8ce6b309590ede98d6615fa1fdca1acc20043e120d5d0b4087a04136215b105fb8293c3c02160904c58562c3b160b8b0f79857cc17e617f3068d8336c16960a8b0bd58796c2d963b153e2c9d1646b760d590fd1876f410317c598f6685b34131e71310ec75d1662f2616310f088763ce262098f161987e8c10720d43064a87b9411a57f998b138249c1a4e0a3b069d85cec2ece0b1704b38345c7fad6b99840083574b63216690f34825a41ad20b690657992643e1208892a4c8233c14b208cb056585b2c3de60bf30bf985e2c11560cdb054585eac171647191d8a858c4109216110664827241592092f0464832542e120ae50bb682b3c3bf23450aa4cd226414b164998f6685b342c5e713104975a266115669e0a44cc7c2411960ccb0f79857cc2f1608ab0be591c6410920a1104328f0028e3316f10b7282d12b633080106ae992a43c2a0d15057287b942dca7369300c85d543eaa0a2f045f9f8643de6088b06359c8a46fa61df52f589046619060d74bf0cc7c24111217930bc58272c19b608490fac8234c19920a1106a1823243c7208fb057d87bec2f960a3b069d822ec2be616670b0b8239c192e0c8b1feb858c4a0331ecd051f580668dd26fe92dd09fa849f416fe98f84822241aba17930ac182e0c2d5e5ee90f7985e2c10920cc90508823243c7208fb057d87bec2f960a3b069d822ec2be616670b0b8239c192e0c8b1feb858c43d9a087eaf74c2f2c14b61e391e6d878443d9a7328a374c7c241aba17930460820443dd274e90664821242f167f690f798560c550974e9860082224119208fb057d828ec1a76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9570feb832dc136e16890ac48215c2dae1df105848262c3b160b8b0f7982fcc2fe6178b068d87e6c19b61e5b0b658ec5412b20d590b8c82a643eae1fdd055e877a43b7a09e9066b87e8c2b461757059285d343cca7eb5268a82b34119a1e37061193a141366161d1f0e5fad618026e31375ac2584b8694eb5afea8317c2cbe1dcf0f3b8767c5dde4f350af89cad6d1aa52b5840085bcc2e960cdb04c08ec5412e2170918d48562c3b160b8b1baf857cc17e617f30af58766c2eb61e5b0b659b8d412b14f35840083574161254c104c58562c3b160b8b1baf87bcc2be60bf30bf985d2c19b615eb0ecd85d6c3cb616cb0f358ec5412b20d59371a826042d324e350fee82c943bd20a1eb71ac25c4d8694e358400830041aba17210b4c87a843fba1dbd0bde87e8c16ea174d05cf9b8c4b86b0d610fa05b0d610020d5d0500857a4589215c10f7487a6415fa15a30bd19299415c617430bfa856b2bfab080106ae877c41612098b05c587bcc2fe616f3068d85b2c12b20c99054c8d41a87ab2c490fee5f75610021f0906ae967542f2575d5840087c241aba1793256a96756114a0ca504eb87a7c3be20b0904c582e2c3de617f30b79822ac1a3616cb0fa29d59410260c991a8352b569f2a0c5f0b2f8773c3cee16d70ecf8bbbcaaaa15f10f7890d54143e0b25386a9a3563de6098b1faf5c35610021f090b7985e2c19b60981042482dc42e121d8b05c58dd7c17e617f304778796c3cd67c55322a82e7a86ab080106b885c246352098b0af4888c2aaab080106ae82c24a982098b0ec582e2c6ebe1ef305f985fcc11de0cdb0f2d85b2c3cd6095906ac9f154173e645505928287ce4ab15e90ef498956130242558b4c87f72f8ab2c9b056685d342f3e78252e1292412c8ab1f930f1698394f04a5c25069d921942d3a095d050b8245cb14a1f33041953e5610020d5d0ef882c2413161d8b05c587bcc17e617f30b798346c19b61e5b0b65825641ab20c99054c85c643fba2c490ef4876f413d209810bab8255c3fae0cb704db8215c19ae1f570f328ec543f46174d059290c14c64a6f79261254a5616ba549520729f25617260af50b7a8280c3afa0cbcaa4acaf5c16b96495840087c2413620bb105279fe14121e098b0ac582e2c3de615f30bf98346c2bd616cb06ae8c6a412b20a990fee82ef42f7a1eaca98ac2d743f260d130f09832f42dc60832a68ac7c242ebe098f051b821228a2b16f70fdb8d6eab22b097104c05a45611da2eeea48ac78a411917115855e832f2a22b080104ac83264dce17e1584a182ccabc2b7af904005b8563e3e4e1586ae95054ac2b09590b4c835643bd21fdcad0ac75f414fa0b92a50ad3c9416b972158eda835b2a42b179304698bb24c1097c15846c85de2b82b1fcd057b5b056fde20d5ca60ac57cc2e1574158fb6828faa82b080104c0857a41ab178158fb68263ab02b16e3161087aca902b17fd0ee25c0563dc60c44a80adab9419326d70a00ac20b43eed7fe58bf587bcc13d56fe58400835743bd215e9164059f964d761ff2a3f2c7e4c2ce60a7305a65af962f261df3283282fcc2f867964a1f2c5cec1a4d7de58b7185a0c17256de584bc833629bcb1dcd05bf5d796c4ca1fa2aaf2c7e8c181a2dc90b2d5e79615a23ad8acf2c7e4c11f61efb051d822ec2cce0c970f2e825742d3a3110a772c7cd419e976e58fc98271c3e2e5e84a372cea4412b17ae58f0e85f347cc16ae5840082564144a16310f2c828c4158255b905088206299cb08010fba857041ab164e585ae830ec3e760a3b045d8585c19ce2bd70ec9583963c5a2080a072c245cceca0a830ec95bd962ca20a5106115dd963c5a0d3b178059d9616ba08e7048b832f43b260c7d0ac95cd962f6a1f40a9b2c5e4c3c660a330b565f5962f865564aeb2cbc3c1a116d6585628245411897565861282d12aacb09430469595962be61f6b06065e5962db608d2acb2c20041aba77a5283285e8c3eea1775052d85ad43de60981068d830d43fb9666584009d7e42d821630ad32c5b9410916a65b4628257294cb17930519878cc2b596265b9d285e8a84cb16f30ef987bcc17e60a5b251487e8aa8cb16313c328862c112178658f8485724159215aca432c20b4d18a1e5ca832c5bccff4a1df2a032c5f8c13f97fa58f7982fcc14b616db35d25de9618d6166b0f7982fcc19b61e5b35d2cec542f454ba5938c82322e74b0d5d0fba8fecc2ee943a58fee8570c11a55da58408858c411160a8b0f7982fcc1a36166b0400835743eea17751d4085b043fba1631067e87a2c685217a2bb52c2a2c6b0156a58f7982fcc1a360cdb0f2d98a942f454aa58ee8835e2e54b1fdd0ae185e8ac54b0d5d0bc985f0c3b8608d31f4087f72e94b09593d629929615321fdca252c2d74be4a1f92ac52c2d743f260b930ac9877f41ac60c730f895fc962c221630af92c258c1ac61592a792c564c3b260c7d0ef159c963f260a13043987e6411f16b25a0928234a964b15f50f265cc96111217c923a258c963f265bc517f096892ba4b08890fc9831ec3cf60a3b0b9d823ec162e15c72f4282322924b0c01055897de45491612595f485972824b09430fd15f8963f261e7b170885cec2d662650ab12c30ec11f62a00a312c25bc3cca171ead12d0c141aaa3feb0ae3833442e7660c4a112c5c2454ca0b08ae12c599c4a0245c4a612d1714960a095d063d8f204a3897825858b8325c147608bb063d8599c3df63b00a012c7e4c17ca1e133f425bf163de60bf3068d8796c3f4617a30b219cea2b78b0b170f8b8325c14760d3b045d831ec12761efb39025b71610021f090b7087b8418f165c58b7485d0a8b8b166706b3828ec2e7608fb0f3d9c812a38b08890fc9878742d66430504645bb162d3a1e2306a65db16151a09ccab62c59ecdc0a09910b585eb163bd20d58ad62c7bcc1396175922425cb1611321fdca962c5e4c10560cdb046987f0c2bca0c78a662c7c24192a0ae504f28301410920a7106425a3161ace40c50b9d82b44c18b1e7b0558503162cce) (ReplayFast.packedGroup 6 0x161d13285d976f8ba1f6d332ec3574e4ba1fa311e48796c2f7a21a8b92ec35742b7a1dbd150487dd2f8bb529d382e571761aba545d067e82bf45021545d86ae85e8cef4a1e5b0bba82fcc3dfa3150b82ec3574c73a479d0bd19de943cb60bf30565825643dfa0aed0bba51e761aba0cfd057e825643d96080b04b599fb2c73b0d5d0fee8346c3e361ef30bf98262c1a9608cb0595831ac2b360a5b0695825641ab21fa3374e82062fd3b095d2f4ed3c343cb96e9d8fb687dd4cd3a1dd50ba159a762f2609330519835c4190a1e0904a283012a53b0d5d0bc999274e23a1fa30bd1979b41a860bb330fc5927610021f0906ae85e4c8c3a08810fc487adc1a02711d0fd185e8cbcda0d43176487f741a360b1b0b8d87c6c3de615f305f985fcc11961f4b065585b6c1a56095906ac8234c3d3216e90ad985ecc100a1df10fa25c4761aba0a5b0f2d87bcc17e60d1b0565859ac3fba09590f7e99fb28c3b0d5d0bc9913b4b5da0a630b3185d4c2dba1e5332f6825641ab21ee93df6820048fda17a32ff6826042de61df30f7982fcc1316084b0fb68f992bfdb08010f509b7b43de60c6b33f6c7db42ee947eda5f682002f7db080105a187e8c97db0a5b0f7985bcc2fd60981055087a842cd96ded86b5823ac3f361ef53f56597b611961ecb0f798202c2de6096b0fb687dd4106a5e14a0f6c5dd43eea17090584827042d420980ab76c200412b20d59064c88b6ab5db0d5d367687e8c2f460ced2d5687f74e74a0afd18085b3b61aba0a5b303688b42a9db0d2505928287a89db08010f8485e4c2b621db105d885e241a9e0b012ab68346c1636171b149d87bcc2be60bf304658296c3e960cab0b6d825643f4617a32f368350c3d3229810ad99b232aadb0d5d0fee979b414b61e5b0f7982fcc2fd60acb04ac85bf43dfa166caf36c35742f261fa30bd18350c15fa15c316a15e9b61aba1fdd303687e8c2f460d433136c7c241aba17930fee8570c15fa0959046582b2c3de60bf3066d85eac11a61f25045283252c0db0801052d8796c3de60bf30b7982b2c12b20d590b4c88b6af75b080106ae8346c1636089b0f79857cc101608cb0bb58566c14b60ceb042d87fcc12b20d590fd185e8c15fa7ead04c087ba4ed5a1742bf56c200411421ea10f8c91e12ed5b08010ae082b04101946ad85658b12460615aad84008346c11361ef304058232c18d61ff304ac9b2b62eea4ce517c75d2b61aba26c10fee85e8c113246e4ac56c35744d821fdd0bd187ad4632160ad8444820b4fe5b1e5d0b4e87a749e5b4f4d04645dcb61a7609670f8b924128e5b0b430ffa5ecb6197a0a1304195acb62be25914a596c7c241a36171b0f7982fcc3b56084b14545b4b62eee1e2d0b1f5d4b6476235baaa96d3d341a76093b05238231c124e08e7048b9f8b4d05a6ff50fbb5f8b618020b5d056a85b542eee29790b1f598b63e12178b04a5821242de20ca8a516d70b41aaa522d844487e4c3eca0a291d34570b63f2616c70ee3828ec11760b1705b3820cc3c3a095cb416c300416ba1f9339929e094899a08330f0e87d9412ba16670f338359c14761e3b0b9d857ec2d2e1e7b0b149605415623ad91f0e832f43f420b9905028344c3b8945cd8f679e7361ae20a84ace6c7ab42e1269050af55c7363e12179306ba831ac14d6166b04b59de943de615f305f98202c2b66178b045587aac151617ab0f658212414620c9506ac824a42cca0905364659336a0320b76a266c7e4c777278250419878743eca095d06aa8599c8b8a0a3b0563858529e9b61050fc95dd363fc66c8caba6c232c159616cb0f7982fcc2fe6162b045585eac17166c8d064a858241a0a0804a6a6c5e2c1096554d8f7982fcc11961df32ca6c5c6cdc99694d844482bec2b0e08c9040a85b443ef17e4d8f9d8db6419796e4d86ae82564cc9a64a4ab26c244c1979664d840082564589279f4ad26c5e2cbd1a1ef30b2194412a49b1e1105a195792849b1f09064a876ac17561fab0f79857cc2fe6178b0ecd85a2c12b61631042487e8c2c220a110ba15fe363ca20a5137c6c21246b020980bbc6c25bc3bf215eeb3c6c790c3f4609e93bc256e363cf61f30b5c6c5c6419894b8d841692912e71b1e8b29b88202c2b860d5b0bd1576362f161f8b0f79857cc14b61feb0bd19e6362f2615b305d9859b2931b080104ac97be43d31618d8f34825a42cb17e8d8ee69d412bd1b0d5d0bc58212c3de60bf3052d85c6ce5497a8d85f283552b51b08010f8485a043d0209b10ad882ec4151208ed2b865b2363dca1f44a646c28ec2c2d748d8be691234131d648d8f6c87ee2891b1e09344687c54da19688d84c58762c17161ef305f985fcc1a361e5b0f359d7929e1b088921fa87e4aae1b1e252d8659c3617c60c6ca386c7ed43e817b0daa4a82e4ab61b740d26865ac362f261fff063687eb43b661f1ca186c7aa411917d0d865e824d43e816d0db6068ec529a1b0d5d06848262c2b161d8b05c587bcc2be60bf30bf98346c19b615eb050d8766c2eb61e5b0b6587f74762a095906ac82bf42b4617a329b298114155a16ad05fa9971415c56c0d866d8c124ff09740d86ae9e0342f7a5d6506ac5e0361a120d5d0ac582e2c2be617f30af585b2c7b121eacaffac34ecdfeb08e7048b94a52efeb08890fc985d9c11ce0a3b069d8599c15f61f171f308797487eb161d050e89d8411916df584f48790c3f7975f5aa4a82bd2abeb0d430f1c597d6197a093539b25e7d619320980acfac35742f26649534ba8260c3b061f53045b82adc3c9e16af055f82ffc3eba0a5304a98217c2dee1df1040082c24a982098b0ac58762c17161ef30af982fcc2fe6162b04558336c2bd6175b0f2d85b2c3cd621e914e0825641ab20d150ba685c64193278810bf790d541302089f040282b8c12e215c1059287d143d5a15ad05d685fb416ea095d043f9fad4b8496975af3a905d4bfaa0d0f0f6b9a9d282eb0ce1052b9a9d2bceb7dd52cc097f543cee0bf91777823bc518e3f451d635a9d63e120d5d3aea9f7549d6a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88921b1821243c525b63069d82bec9e595b63a07282f8c3de2171d0b3691e842fd543638f84858442c620c8b0545857cc17e61f6b0ec5820343d9208ed0b845258e3e1217933e118222c1916168b0f4587bcc2be617f304058272c19b61f6b0fd58356c11a61fc30af282e8c192a2671296287944109216110ee482032c8c708890bc985e2c3f16084b06258292c3de615f305f985fcc1016088b046582cac2d561dab0bb58296c2e161f4b0ff58216c12561dcb04ed828c42c6237d31d8a821442c221759054685f34a94608d304d99ca8c3d2a0b9535788da041a065aa3069d82bec12ce4f4d0f2e90c3441315aa3848b82e4c3ec67322b951d348c1a7608e72a4a9428c12b25d8d1b40877c43d3154a38bc98214c12861ff505d1834cc18460bb9064a5428e3e1217930469826cc9a460d3b048b9039417260be30fb19cc8c3ea209290f94859b2e64715e5360285c64192a0c5922229e7342cc94d23a7a68dc42ea470a310b18825444e41452386a88208c3b195923bfcc9d2f4fd6a17f937fa829bc1a76472d0bf68f982dc471f09059283494123e159f0b8482c2414e22708b511c20043e120a310b18830442c2259b8be11c7c245b026c239390858c298477f993f5a9508edfea6423869d9108e15f64202bc11c3564ab8633073de19ca82e0477bc306ac5408e1a4a6e4d0f6b5008e1a4a6e4d04cf57f0e12b27dc306ac53f0e894a15f73bb28245acf871e2d3a5e51f0e3c5a75dcbde1c20041aba1631288a93854931a0ac10bae82062fb870801058485c2415421ec104c05570e1aba0b4304f498d643b4559c38400986341ab949c385e78797cca8551c3840083574f18617550faa833543cbe1f75063587bcc2fd60cdb1d8a827e42f2632e93bd28250c11a60bb30ad985eb2d98754c304ac9c7343d3154c38412828943d324d42bc61c20041aba65430f34825a48e8550c3849487d42c187355104c55030e164a0d250f678573c13f21e592ba1c232c9b0a0ccaa3a1c27e43cb21ecb0405825ac3baa1f74a9a1c30ec12760a3b069d8599c15f660aca6a1c20643cb17543855887b44def1654384fc87c24d28617892d465a50e10025d833d019680cec86637d2cbe87dd42eea17d517e55d90e10021f0906ae85e4c114a0aa506a993e0c3eea17750bea9010c3de60a5b0fd185e8ce74a0cfd058d8226c2be6080b06158216c3fe60c2316c4826028087080106ae85bcc1a366dfca7c1c357418d6166b04b587bcc17e6080b068d8796c3d961fdd0bd182bf43c4a0958aec1c20041aba0d730f8a90a0cb55a1fdd2341831ac3cd6096b0f7985fcc101616f305c587b2c12b20d590b4c826043d821708a341c20041aba1f750bba85f542b6a1efd2c34826028507080106ae85d742c860bd5328187dd418d60a6b0b35825ac3de615f305f98202c2de6174b0bf58346c3f361f5b048587dac3cb61ecb0ed182564cc9a0d5916248cc1c18261e9904f4957f418460aa10f5087a3414d96503840087dd418d6166b0f7982fcc2de61f9b05458796c2c620a310ed183044deca0980ab01c35743d6a67e52f0a5e80e17aa2bc8ad01c3574f6fa0c6b37e2859aaa40715f922465880e40d20c7aa101c259cc1597c03844e82db2b8071dd50fba831ac3cd61ef30bf985bcc2f160b8b2dfe5a00e8006176ea401c22243f2616a50f52835528007168734a682d943d221f38a7fec2c242e1257fd840087c2414e21e711df856ff6a7fa0b08b5fec20043e1215f1187854ff610021f090b84859c478b63bf0b6fec7f742b6a0980bafec3284130155fd8f848590c51023ea10ae482c42d3fb6fbd0518527f6991a1746b8fec20041aba08253a7e93df43de608cb052d85e8c5ce21dc30fee82c6c113615f3040587d2c3fe61f750bba85ad413021e990ae087962e9fb40fd2a7edaf9414864264a27ec31ac2cd677a50f7982fcc1a360cdb0f2d98a9281fb08010fba85dd4186a3178a7bec357411d60d1b29de87f728efb665d3ebe5edf610020d5d0fba85dd417aa17d5333e58df684ca094326be5f5f61aba5c5d2d5687f729afb17930ef99b054a0ca0bf30ae19e592b2fb0d5d0bc9831ac2cd677a50f7982fcc1a360cdb0f2d87e8c2c86094321d2599f62d6a467d855a8b202f4fb0ab50fee569f610021f090fff8220419020a81067082b842dc21ee104f087e2414ae09570aeb87f5c1a6e1737065b826dc2c0209f936de501f62b2273bcbfdec250ce71a08d2b7dec222c15161e8b15e987bcc17e6080b068d859ac1ab66264b9dec2744196153bd8ee182ad43b1943bd8476967d2fb7b1ef3066d8ec52db7b1e252ade536f63c8609e93f82556f61aba473d04b98ec5419b616db0f7982fcc111608cb063585dac2e362ea104ac8356410ae0ae90534952f43fba08990f7e82a643eae16d705fc83494105a74bd33f6828dae97b09ed3aee552f61aba09e90ede85ef43bd2175732bc8303419ae1e370f3282c942c5a15913c6e85db413da1f75051b51cf6ecba0a3722ee8ba8410ae0a691014944f4cf1a175732bc827b415e66b5d0fd18796c17e60acb06ac877a419ae0b253aee544f61aba1793336e82bcce87a08cb05659ab743de60bf30bab8346c19b61e5b04f687f74e95a1fa30bd18570c3eae08d3366e9fb72e87b0c0106ae825641ab20b1904f69d7742d2a0b2506928335c2dae16e90b8c82a642eae1f570fee8346c3de60a5b0bd18270c13a208f90f438261c14761e3b063d858ecdd6a4384baeedfad4ff325ff517805177611160a8b0f4587bcc17e6080b068d82b2c1ab64758bf6ec274412861e370ac8924145cf20cb0b36ed95e417f21f57149d9d2b2d5bb0d5d046582b2c3de60bf3068d8796cbcda1fdcb66ec30043e2e5bc5069d8358412c23248bc6ecd7842c3a095d0b338799c1ace0b67051d878ec2e7608bb0b8382a1c3cf61dc7069c832c4dbca0d54b5aec357414861dbd0b21835643c6e08cb0565830b43de60bf3296282a2c3eae2ea10efc8215c14d2159104e8832c415e67e5d8f3d885442e76) (ReplayFast.packedGroup 6 0xd4b046587d2c3be6171b1add9c08aa3976acb30e5cec5419b616db04ed87bcc17e6080b0445877cc149616313065828c2d59745dd0b18828c4f99635bb33c69e9b2f997171b044d82fcc1016084b0ff99832ac9970cdb0b6d87bcc17e608cb0ef985c6c6b764e14b065c20043e120a110408966e2de970a310f848b60414a2734b1add88b1cb69739291ac08212296977f6904245cd2e10021f090b8d8226c17e6080b042587fccdf19754b868d85c6c11361ef305f98202c1316084b0ff993ff2a2971631051882844102255b8af25c200494960d5ca725c249cdfe9764b86169dfd4bda67b8b069d8249cb5e56a4bb82585c22949717550faa8235419aa09010f8087b749e656c4b8fc9823cc2ee60832aa25c3234b0961f2710348b002b097095d1e508323290970ba5064a5c12ef40a158aa825c20046b7645dd068d8226c14621ef304058262c3fe6478b94d485822f717093b1094834ec15f61f1727868f982c717460b05ae50e2e151a6d8b2ec5d5254b5e56d8ba7999aa2c164a091f06b89582c3ffe17a505d29da2c2e860b9b0bcd82fcc2fe61deb0b0d830741359768b8fd18af4c2cb616310af98242c11216a8b8bc983494164a159f048f835c4891608d325858336c2de21ef304c58582289171ee53b8587e8c81160c95212685eac2de23fe2a045c2e943e0a174306ac918143b35770b8f2d8256c17e617f3056587eacc9e60d58a585c7c242f2608d3066d8276c3de6080b04458296c149616310fd18212414222ca0ac85c5e4c10a60a8d38058340cb5e64f3305928247c19c60d710fd29582ee41608ed0f565182e3b6a089d047a835b42c6a564cb905c27ac2bd60beb0f79857cc10160b0b0bc5858ac1916158b05d587cac998a0a311ed087d42e01717932a4a96bcc9e660b25048f87e9419c60d712af9878cc135a09eb0af582fac3de615f3040585e2c2c561f9b05d58596c3e564cc53c49557ce3e121fa315e995bcc14b61e5b04ad858c42b921ef305f985fcc2f161d8b0fd58f684109156f3867182ccc135a699305ed56bce18020b5d0b7a82bd42c6a1e352386832f2f9e71e3f399997a4c2f8a0a8d227992ecac9e71f05064a513ce3e121793059283494123e159f243987bcc1616178b045585fac3f360cdb36b98234cd8e6095b06ad85fcc10161fab0f458a40414627c230b9487d42dae71f090bc98214c3dca49633539945cc14621f510f94824a4c0e551738f8482a2c2d160bf30bf98762c3f560c950bd2821242de2160906829dd32d4e71793059196acc17660a3133168322c2c226564b639c5e4c11a6094305d18308cf8460ae50b45894a45201487384c5877c4a0e70d710b04581ce3fc6166d0fd98206c17e6083aa7d9c222412762129069d87a7415f67de33d728232297670a8d059283494123e159f395987e8c2f46094338d987bcc131608cb2542835642e0a49b38ef885822e3671f090bc982c2c2f1617eb21499258c17661ee52d59998b4191217a5212656ace3e121f5104949e632e5671f09052d8796c12b60d5b0f7982fcc2fe6080b058585e2c3b160acb0fd587a2c1ab20a313e1187d44125217290b0485c1419294f33b99994ccc3b9a5ed3069d82eec180208e10ac087d82e6674f530f1f54cce3bea0c2d3bfa97b4c1a7609172b19944cc762a0cdb2a4a823b481ca0b930f7987d8cc5a55133bd198340c11da40e505c982f8c3ec656d33169558cea92a40e524e982e4af467549504769039417260be30fb187c242f261fff054698b4c3de6178b0bf58786c2f5a0c6d059487c7410920bb31b9485e8ac0670bc10fa0500ce3ea209b905dc876e49ff14fd38f8485e4c5ce2095125c98212414ca0a3306a182b24a98665d304ac50f4e3e12095906ac876e43fb21f51064482242cba70c9506ac87a642c8a0c85040c5274e16ba0c250b128567c123e0d1312eb57b4e15f609670f8b97a747cc156d38f7985fac18da17ad0ef882c742b3e1e5d2969ccc84a62962d38fff8222c131609eb060d858c42e120b0906569e1941ae21df1060e8247c2b3e0c3304f18fe0a81a7452306a891c1411d56f5384169a9929ea74f933fc994d4c762a0cdb0f7985dac80a6082d2c9199e4aa6a71f09202982f442ff26881053782d0c90a61fa32af28296c2cb61e5b04ad85f841a221ef30af982fcc2fe6178b0fb5859ac3f5608492396827942fda082d1f30834ec12767c5336c9835d4147d7c538f1296e4c192a312906328276412ba52c506b3821442e765b8ca429c320c147e1e2d26115814eff325422a029d5a4c16ed7f938bb69ee4c13da0a3ea7c9d364c16ee67c333c9c28fc19da7b9386419470ab7270c831ee4904629727179306419046418d677a50f7985f0cd1096d93b75a830029b270bd12b4985db413da4992a2c9c5e8cfaca1fa2acc9c20741665699385f9877aa93270a3f04ba859ac17e60a8b3f928d5aabd270b430f08858c478520c0cab49c7894a52566938f848336c13b61ef304058222c14967522a949dfc4cdc260a3ea149c5e4c11a64963066d82b6c3de615f3052d8216cf1270c230bd15624e3b6a089d0f2e8599c14760b270b5392c92fe271f0906419046418d60a6b0b35825acef4a1ef30af982fcc10160b0b0bc585d2c3f360cdb05a587dac151617ab0f2d87b2c762a0a310b188df4cf8460a8d2a51858443ea27e13861185ca4d9856e138f8485e4c14ea6463054685f34bbc63b153d718214c186609433ef1834ece82608490b08820746ab974138bc987bc4afc60a3104458322c2d161ef30af985fcc2fd61e1b0fb587eaccdc61ff506999a112afc71f090f9499b8c2fd6081b0f7982fcc3b56176b052d8316ca9457de39a5687e4abbc71f09066d82b6c3de615f3044585c2c3fd60a311be99f08c3ea209290f94829bc2dde1df9337193b8e1a76096719349348acdc740e505f1859b2f5c71f090bc99258cfec608d3066d82b6c3de615f304458262c2d561dab0b85828c42c6237d30fa885ca412521611064a858241ae21664bfb1c26cc3e12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb090b8487bc43d820c7125a55e01e1112095d1ba48599c1ace0a3b0b9d823ec3cf65ffb855885ac411a23570bbfdc23641192081506bc51fee1802166729fd828ec3b4233c0b9fdc7d0c161953fb84448599c1ace0a3b0b9d823ec3cf60cb104c882324102a3608bcfdc76641322161d0658831ec14f61e7b051d878ec2e761e8704538359c2ef230790bc685972f5f70889061d824ec14760d3b063d87c9c2cce0afb04649b3ee1322161d183c832c43f1a165ca27dc2004f1f7777b2c7dc280412e2170904c582e2c3de617f30b798346cdef752b50b659b932eef708012cbd8fd7c1316158b05c587bcc2be617f30b798346c169616cb0f35826041ab20959270a87a8410321fd505ba565ee10021f092c3d85c241612167124109b1eca56a0981101087bcc3fe60d290465876ac14b6080b064a83564113617d90632827a4c4da15a2b63dc20043e120aa105788256410922d530465561ee10020d5d04c582e2c3de617f30b798346c2d96098106ac8256413d24254b3ddc20043e120d5d0bc98280412e208350b848d7241316158b0ec582e2c3de615f305f985fcc1616178b04e5820ac1a360a0b048585f2c3d5615eb0bd5879ac16ea68bb0bac9e2ec3fba6cbb042487c4413ca1dc1064a82ef43fd216650699856b2d9771f09064485d44a58a1fed0471856b2f1770d5d067e8cda2d1770d5d0f5a8801c3fba0865048885fa444015f3b8b0e8287411920833040a8d6c45c623608bd9dc23342d6a1774b59dc35742f2615830ec182e0c2d5e0bff0fae82b7414a6095304fc9a96c12e60d150b8a9436c119a1f09301d9a8ecc60230310f7982fcc131608cb0f85828ac161227c11804831e2d47708010f8487ffc14020971041a90d542e12098b0ac587bcc2be60b0b1564857ac1436175b0ba882b8c19123a8ab01dc20043f2617ef04e89476c16de15910658831ec14f61e7b051d878ec2e7608470ba382c5c150e15c7306d8280412e2435518d48227c15d20b250f328355419720c152d825476ebdb661db84009db6c9db60980af6dc25c43dd231a8a76dda3542de576db840087c243ffe0a010af8826d4a9820b0904c58562c17161ef30af985fcc2fd61e1b0fad8242c2f9616cb0f1c95bb42e220c1306448aba2a1b748eb0ed15836edab615f105848562c171615f30bf982d2c2d960d5904ac8206416320c990f028217c140a0d2505f29009413896d5b840090d54130216f304f9953043de615f324109dca43e961e98a8adc56443cca0d38a0adda354c6017e5b86008214415a20c790fa0828ac11822ba8a32dc5ac415625a5b856896d12d4b708010f848568c14b61e5b0f7982fcc2de6178b0ec59666ae8b7645b05669700ac8b7157f069785dfc13f20af324cd823ec15f60a3b069d831ec1276479b374d82ac2ef3717750b4699e6e156a5964a3cdc3004d4366e9b0b90980cc1961739b8b7688102a73708010f848ec5419b616db04ed87bcc17e6080b04c5877cc1496599b8b84963ac1611499b86009386c13f2771b05e09ea6c19626e9bb50d8bbbc2be20b0904e88a31c2bdd7a9b8fc9831ec3cf60a3b0b9d82c9c2d4e0b170ae3857d4d4362eef2fea857c42f3e54c1058483494171628c70bf9857bc2d9609d105f293854dd8a611b06aa5dc6e3f26411b063d828ec164e16a7058b857d4d4362eef2fea857c42f3e54c1058483494171628c70bf9857bc2d9609d105f293854dd8a5a25308dd98142e3d411b844482ac42d620c911d005386e18024a1b069d824ec3e82172104fc9a86ebfaa72b4a50dc21ec2cf61f070ac38271ce7d60ad90f7c82364803616b1055887e44199239bb1003827442bdd701b84da9ac342e5a0b74a00dc300459d20c010ad082e8419621f9106648e6ec758e15ef06bc82f94f1d573eb84b7827e4b5d60c3b059d828ec2e761dbb04bd8791c2c8e75430600822242ec217210ad090d541962171f231287a44164a0d55046487dc4edca17e50f7189f22b5d70c01044487d042e4243550b8f91894164a0d5524928568419621e91046485f94f1d75fd50bcf563ae12e216711df8523ae14b61e5b0f7982fcc2de6178b0ec596ff2ded76bfd058453daebd560d46bbb5c23641af1576b85729ae32ced70c4d0f2e51dae2d964e14bdb5c35742de61ff30f798202c1196089b3a5250dae3df67505045d8325c58014d6b85d285ba42d09556b857285c649ff250f8bcb5c296c3cb61ef305f99c5ae1a360acb13a3585ae11121f93057d8259c770215ed0ef682172acd709d1297c599ae180216f5057a878d4e6c96a6b862687e442c420cf4a935c256419325414a135d36f43ffe74ad36768346c1636171b0bd187bcc2be60bf304118306c12360b6b0f8e830743dea7bacafd5d642c87156faba80a926329f570d3b27255deaef95677f52a4a59eae7da26f4aa3d5ca4ecf75725e51d8a99e34e9594bab85589ceae10c21f40a9d5c2274e42963ab868d8336cc5497dab8f4e9abe2bb570ac10450826029b57178b04258292c3de60bf304058232c14b6171b04ed986aaa35715832238586ae762a17a3375587e8abd570d3b23555baae1aba73593fb45daae12ce1f171600924128d571f172c555eaae18020b5d057a85bd42f6a0bb50b1a9f9343e817cabbb259ee2c58020b170f8b828ec1a761627047396bcab1572c012f695a2ae1876093b051d834ec2cce0afb1fc05fcae6f021e5caf95c5a9c3d4e0a3b0f1d8599c2e2e4904a395cfb4414621f0916c082944e69635bb1b1096d2a86570b5d04738245c81ca549506898975c1725652bbb969392a8a5778d937a55e4ae18020b5d0ac0878d4141208f505da832f43f3208c3047c82134171a32710f86598ae10020d5d28e59e364de96163105189772c12a2165139a58d6ec90561dc3315287f74e8121e5b04c082fcc15962c48a415c20042f4650650f2d8260417e60ac11e545bf2e3d0e0987051d878ec2cce0cfb0b8b9fa72b7971f090bc985e8c3f461dd9041c87f64b50a0c94aee5c336c15b616db0f79857cc17e6) (ReplayFast.packedGroup 6 0x7f3786008222418f61f27054b832c42d2209910ac89219c2f420ba1329b85c5c112e0c970f1d85cec11760987044387beceff56537844482d743f267c370b2e85a743d3a08330464833ec15f616fb0f1d834ec2e76098704738221c11b2177906bc85e342c460a95065e8aac4e7f57c378fc987674143a090d041987934182a1e230ad3823e411760b86a41bc23ec2e0e1e87041385a9c2ece0b170ecb96f5ce7ad77d786b391fec2e7616910f3d832c2b7af08890fc987674be7573d78444859743d3a08c904c8832c414f6167b0f1d834ec2bf617c7045385a5c122e6396a4ebda314971a465b063d829ec2cf61e7b051d878ec1a76173b061d826ec16f608fb048385c1c3d0e08470ba382b1c104e16a70bb38765c157615fb05438331c2f8e08a70b4b8245c2b8e6f5737cb87d5c19b216ed31ab5bd5e180208890f6882b44b4b608c90fa085874c04e162904908b5c42cb96357844482d743f265a570b2e85a743d3a08330464830cc3eca09910b1494b14eace08710f79832f413160d090600833c43be216d706928ee64814e1f40ad2bc300411120b5d0fc987674143a161d041982324142a35b11d84832f4157a60570fa085fc42dae0ae50b8c8e48455916057860085604c14e0d2505045be5e11121f9304e898e5c3b3a0a1d0b0e820cc11920a151ad88b8c47611639786008222416ba1f930b2e85a743d3a0833046487d94132216293ab3832f42c467e970646824842e697e9785ae87e4c2e660cc3046c9b59c3ef217fd0b0185a5413256a9786ae834542e2a3b15065187a8c19b60adb0f79857cc13160d4b046582f2c3e960c2b0f1c831e42e120b0906ac825641ae21df1378bc20642eba1e98bb8bc35742f266e170eee8318c14c6166306a7829fca62f0801276d9545c130215f104da831b4d1aa17eaaa8bc25c4106a59cca28bc2ac42d62169104c89245e1802562504445445e18f61f270b339b3eafc2f089704195785ef80e49c6b70bc20043e1217930b769805c3d0209b10ad882ec41512098904c787824891a098b0ac582334159a1ef30af985fac3c3615eb3586859d4155a2a890b1987ab2c02f080106ae98f9c2eaa1f55051f9df9e3e120b750635879ac3de617f30bc582e2c844973e785669950aa7cf0be504e258f9e180208890fc998b9cd9ce15ed0ef682fb43f1e172f059f85efc2cba4edb177798d9c2cce1e671d19828ec3c760acd061d8229c3cfe44e70b90826d43e820b750b48857542e1962e7840087d7cf9cf4edb29cd9539ad9cf58e73453831fae9cf7b873db35539e89ce0a013bbd5139e1002760704c05639e8e8e7b6729cd9ddeccecd50e78b8387a1ceed540e78b638571c1476173b0b8387a1c3cf66286b3b3c59fc2c7e7366bdb3c2fe42ff2539b3bbd8e9fae6cf796728138563ac6cf1e6b0bf982e2c7ebd5d6795408262adacf17070f439f052eacf2ab10fa183232cacf08cd227e9eceaf2cf69672813878bad2cf08010600822243f2673a73a2d94e6c9db609810b909369ceb4e49c704f78274417ca7067243382f0419620c7b0f3d828ec2e7608fb059385a9c162e15c706b3857d4dd8a5ba706aa5219e59d20c00b833c22243f2668c525c682ac4b44a0c7b051d823ec164e16a70afa9bb14b74f08330fb285acc6f9173a784009409ca7364edb04c085c84ab4e4da786929d69ebfaa0b9eaad3d169c938e09eea2d3c2744bfaa0b9f05f29069c818a47fb0b4897f1a834f0c013b5397f1c2d2271870fa05da9e8cb64b8d2da295b14818e0c7b053d879ec1a760a3b0f1d85cec3ef60a27047385c1c3d0e16a70ecb857ec114e15c724535a29ea73644faa453da09c18121e9d10585829e19b240a7860082d743f2615810b489489cb24e0d5534139809c18121ed10f4e85974143a08330f098d6c4197a0d3516188e0c4164208e50f429e49e2f3209c4ac93c300411120b5d0fc985f943fca08c90604820cc2c3a27190bb882484140a2c890b9987d0c197a0d13240a8264aa44f088905049a09c152a64270464974943d3a0a1d0b2e5909e11120c490b0e8dbb42c29682786aa9809c6c1170278481832f2a04f74c7227d5809e1112161d0fe489c62bf8f0c010fc9832c418f60a7b0f3d828ec3c76173b061d823ec162e08a70ae38359c1aaa79c704108f74410661e230f0985a74d70979c7860087d043b425c86a4e3c7c241aba30311baf82fcc109617ab0f2d82c242e121ef135fe821242de61ff30b6487bcc10160c9504658226c12b20d59044c856e4ea8974c79d8a8336c2db609db0f7982fcc1016098b0ef98b34414966f6aa063c30ec12760a3b069d831ecad8a16b10ac88e9fa8e8f58fb04005ed1e1af2246134a35ad1e3caa2c013101832c2a68f09d12fea8767c1a4a0be504449a51c147608fb0b539bb143c9a4a2d1c205a51e11120c7b0b638599c19620d5504ae87974185259e51c205d91e85e25fd5068782f941aaa1e6532c38783a948f17671f5687cd2a48f1d8b056597f0a848f3b15066d85b6c3de60bf304c58232c3be65fc2a223c796c17e61d8b1faf5a11e13da75f4a423c3494b3e9704784c88df82a08f0bf93d425811e2e12098b05c587bcc2fe616f337bd5de1e6ebe1708abc3c35343c9a087504915ee1ecf765edb21505ae1e10660a1d04469081c2e19638784008357458920d5904ac87f742b821efd05ba5961e3ce215e918d45e61e159a51c2acc3c222412ba75053f955c61e11121f93061d824ec14760d3b063d82bec3e0e1f170658901f4132208d904649a5343d3a1e23309258a1e19620d790ac882362b90f08892783859743d3a08c904c8832c418f60a7b051d878ec2e0e1767058b855ec2bf617c70b4b9b41a9e0f08890b0e8767411923609104c82ea414760d3b0403831ec118e1e3b065885c5c7d316d07844482d743f26165d0f4e85a741192083304c889c643eca08f10f718ce6452a20cbd0b9a82364f3f5760786ae825c4106a170905c585fcc5dde16cb0f3582dd43d6a43d4a103c7d0c2e697c07840087c246ebe))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc97051d878ec117609fb040387becb8be4867056887684d68e0ba91ab85717e180208890b4885f04d68e16291d005117efdde0c00bc2fc2e2c3d965fc2b42fc7654f43d485f860085a442f8228091bb05017ec23e169104c887d046c1208c90bf887fc4b3e9479faff79a29af73f0d5d0466913f4e9fa17752d569e9f2c73f499f21cfc336c2db61ef305f98232c18d6171b31c38c0c28b3f68ab04445e67e17f25e1705775a67e5e1e0958a4cfcec54893e303136f782fcc3cb67a9f374fc7bcc1196769f84ac835644f8208993b975ea7e10020d5d0bc985bcc3d3609810f8c967bc136a1fd50fee89b042b4609fd06a19cd12893f0d5d041a87ba41ab208cb066582b2c3d961ef30af982fcc10160d1b054d8796c12d649ef1e1982dd2b63f5e170b675ac7e18021f930b98834c4d23e584b050e858749e1a08331b048d6c43b4267650b098784c1411691f860082d7410425a150b9a5847e180208890f9887b4415a208c90fa0858742c5209212a255e87e5842255113305a87e16ca0d38a50fc5ac456d27806a90fc2004f83e0d5ca10fdc11ca83d7c1f8466913f4cace74fd233e85dd2a83f088921b597cac11921ed10f4e87932903f166706b3828ec2e761e7b228b5ffbe8fde5986aff7c20043e1209b10ad882ec415125b0ca3f7c2744efad7bef9b2482222b7df088937a99196c90ca161d063d87a7465217defad3e82b343c6d6def84008346c11361ef304058232c3fe62fd0acf7c9f04136a3ec8a4f7c5e4c3c866df50ad18238c54e17eef85589ac142d616eef8f8485e4cf25e1725045283294154a09d7058787c3c179e1fcf0f2f8257c15be09df0aef85f7c3fbe1d890baf85bb4151a4f6f05fc945e419de375f3037822643e32772f1de49a1ba9edf0c013cc38237c975e70b706778dd7cf3c21e9f0692981bc163208990f8c9a1bc3de60d4b0465831ac1ab20ae937f29dcbc2c3e086f0ac8879944ee20cb10f6882b4490ce08c10be08208410323fa13d7d82af43faa16930f718324cfcb60b7504e1822d488de0a3b0b6383554a22e2268a237c2d742ece16e738135a1be100216f304c0825c42e11606f84ac8232c3d961ef3040582c2c105617eb0f0d825ac539215f1380d83422975f0c01346292e348cb60c7b053d859ec3cf60a3b0f1d834ec2e760c3b04dd82dec11f609070b8387a1c108e174705638209c2d4e17670ecb82aec2bf60a87066385f1c114e1697048b8571cdf2e6f570677833646ebe78af0fa09029c1a4a79e10f4f5e2be2e427b2f0f798232c1ab20959057482264dfca161f3b979456c10dd772f8400835743dd209e916405ecbe10020b5d0b7982c2c105609810ba88a72412e22ac90b8c87824157a1e9f06788ee641979792f840083574ec5e1e690f2b877dcc25f1f092ce18c6a4119616cb0b38887aaec5f0d5d0bc993f3c13ba15dd04c18560c3b060b83045b8293c3c9e1ddf055f823fc3eba0add0529821fc151a702f3c409d16c3bea6b3ab817c2ae4df9e0acd11f883454d476415ab7e7d111c3b454fcf840087c24ee2e0a81057085b843dc20a5704ab8575c3fae0d37065b87adc136e16010680969f4146e0acd0f1b9c23c3d2a0b95042a82fe42ff265790fab9f004f11e0cd73ec79fd3c1ab20959057482c642dda548f37a785cc42e120b090438833c4d19e161d0b14827ec3bf60a3b069d85d1c1a8e3f14b467cd82441320a3b069d8791c118e3f14bfa7c232cdb1e0ccab7a7c300411125d4f0b338359c1476173b061d823ec3cf61f310b48826443e82778f04645753e18021f932627823ec19f60afb0f7d828ec3c760d3b045d831ec12f616070f2382a5c3d4e093b064b87cc42d2209910fb887d045eb20a61293b859742d3a083312e985ccc3e86091906225313e180208890fc99163c3b3a0a1d0b0e82324c71e0a3b063d87cc42d22778f0fa095e3c75ea093abbc7c5fc45eb1578f860087d042c761e3b061387a9c172e52771ad8831d2c71f3609067882c22fb1f098b0ac59b63e3de615f3296285f2c18ca55f4a2c7c222416ba1f930b2e85a743d3a21bf0464826443e620c7b053d828ec3c7609bb0bb382c5c2bf61697041989c6467320c330438832f4a58a3b990f79833c413161e08aa47c34c43da20ad120bc5e23e174a16e906ac88d0c1871708f860082224d52e49d7385b87d5c2dda43f70f6882b443c6248670be082084821e16670f33828ec3c7608fb0afd8229c1192161d0b1482d9412ca0c8d0ed285d5c19ae0c430f1c85ba4571217caa087c2224941e1d9d0fc685c343e4e0aa7051d85cec11f60b1705fd92e92941f08890fc985974143a161d04648e18419f61efb069d878ec11761f7b046382e5c192e0c09041992fdcbfee0959380099fdabfef0b190b8c85b5c1a4a1e1305e259fde2f72087905728270c76ca16d6a5fbc33943fca16d70b8c9a00287ef0c0104449dbdcc1ee0b170b8b8325c14761e3b045d831ec3d4e1efb065885a4413224867046485e843d3a52770b2e5dbde180208890b338359c1476173b047d85a9c3cf60cb10b488264490ce08c90bd0876843d3a0b4d1b048270c19ca17e536e285b5c105617191c90583de11121f9325bb828ec11f66ab70ece828742c3a08330464826cc142a7076a5bbc30043f260c7b04bd8791c1962169104c8856443ee248670bab85e843b424277067d878ec3d4e52770b2e85a7410660c33296287bcc11960d5904ac82ba42dd21719066b95e141aca7014a93bc7674121a1e4ca13bc22243f266ab7046487674143a090d0f26820cc134e0a150b9d8281c1751707786008357416ba0c3b05bd8241c108e1747041385a9c2ece1d971b048d6c43b420cbd063a85e643e820a09055e82d342d220d250f098270c196209c52e92828143b4a1e650bab9badc3de6082b068d9cb1410f16eb78bc98232c17960d5904ac957d41132534504695aade11121f930b2e85a743d3a08330464830cc132252c5065887bcc14f6098b0f1d857ec4e3208710b845c2de13a277d73f9b828ec906d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba12073835e41aaa08d936258221c2e760896cbe0c31ec3cf60a3b0b9d82c5c2b8e6c4b06aa76f0618020b5d0fc9a570419620c7b053d828ec3c7617070bb382c5ca1ce08a7046c82e843ef248670b118788c10420cbd041987d0c2d660c8ccae0c30043f261fff0bf082f0490ce0ba106bc823e416b208d90f119e23c110e1f1f0b9d83594fc2de1c18600823ec19f616fb051d878ec2e760c7b04c38221c196208d905e0835e417424866cb60c7c243ffe0ce505f287e7c9a9ae2c10b788212410ca0c950ed585eac3de60bf30b7982b2cadd9e2c1aa6082c245e1e56ecc160c300411121f930ac8832c418f60a7b0f3d828ec3c76173b047d87fec120e1e87058b8765c2bf61e0705438229c2d2e15c757a082a542b2a0815060a823241066091d066187acc2c527567065c87884170a0d18d7a0c22243f266c4b06aa82d942eca08c90419856743c460ba90f39823e4b40a16c533927ad063ffe0d25059287e7c3e3eb341a6a69edacea96e341b726a8d062d9617f305c593ff3fa830a710b846f506111208690bd482323da830a690416ad5039a838e010bba82634cf35b541f0a0b4504fbde73e7049f8763c19be1d7f0f3f8237c126e09f958a082fe42bdef1418f12952fb62831e253a2d7450614ae73e705c7785063bea1e255100705061aba179306a187b643f720c2b0515857cc17e60b1b056d8266c3fba40650469799063f860bc3136098c0416361ef30af9831ac2c160b75622082fc416a209a0d920c5e4d44821fc305e1bf1034483db810f5a9dcbdfd01fc41d0409dcbc3faa1e437a209b7d411c6c90104697d1061536169b0af982fcc19961fcb6880711063e121fff0fea8bb244d82630106a182c6c2e361ef30af982fcc2bb61feb048d8236c10961f1d0609821242f5a1fed74807be061002082b0bf58786c1a361e9b3180829e4b15a09fd0f9085f8cd61a0d2d6d8076e0610020d5d78c0bd60416ea0c6b0535825acef4a1ef30af98202c61d216f3066d82a6c3d96098124f787ba43fba08990f2c7d60610020d5d0fea820d43fba0981044c85bcc13e61ef30af98232c14b60c2b0f2c992342b45f18184008346c11361ef30405831ac3fe63f3305ba7fa0610021f090bc9bca043faa1e430ad18cea414b6165b0f79857cc2de6178b066d82a6c13026df504888330411c60849046985c751e01f2818400835742f261fdd068d82c6c2e36089b149d87bcc2be60bf30405859d4181609eb060d8296c16b61fdb042585b6c3fe615a304c08350c11a60ae3444082dc412221dc0c440c7c243ffe0849060e85c759c020cacd040c2f0c5d9226c13b978346c3de608cb05e5879642d724768c780c20042b460a5b0f2d87bcc17e616f30b358260479e60835548076c06100217930fffa34041a8608d3066d82b6c2db61ef30af982fcc11961feb048d877cc3e3a0981053687c64aa8a1e58c680c5e4c2b460a5b0b2d8c3a43de615f30bf58786c19b61ddb35868234dd2030b2d05996a407c20230e8e480c336c3de608cb05e5b44063cb216b92c28784062f2615a3052d8596c3de615f3066d85f6c551208d36700c2eb43f658e01bbcd9c7f3ec0346ab21b597cacb30e0d3b0b338799c3ef61fc7048b828ec3c760b170ecb8779cc87d8a01860082d742daa1ed5210f6480618021fa11628688063e1262ff067087e2414ae09570aeb87f5c1a6e0cb704db827e5b002792f0fce85e742b2a1f950fb9833ccc2be72feec00d1aacf716436b069d87dec3f8e091705799661cbe5616670f338359c14761e3b0b9d85c1c162e1d970afd82a1c3bce1e7b060082224a3fe481f23f787d5c19b276f70f18856843da21f410464820842f821fc10b0e9a87c2c52685f2a25547fe180208890f4a82e5410aa17f93e009e87cd63e611f0b48826443e8208c90bf88d822e5ff1e553caf8b002c5ff0c010444905fcfb7e1eb106a482d243e1e094f0fa782e0418820af3287f523fe181e159128bf543fec6fe1591060787be4ddde5d7f3b55834ec177617613b039cdfc2c1e09d13a3f82ac2e6ff439f1d8a9271ac6ff697f2abf82be4baff0bf90b0790e7c762a497eaabfddaac1a760bbb0bb09d1fc2d61697f84fc9bbba92ff760724e35c5fe13f27b9ea8bfc2744e8fe0cb0a0bfc300411120d410af08778417c217490fa48595c3bae16b70edb8760410826b47343f82be417f208d721cf8ec54e9cd747f863d879ec1476173b058b8359c9209687f8fc9832c418f60a7b0f3d828ec3c76173b041385a9c162e17c704538359cd70e0b5d248285a743c9a0d4d040185bb418e97dbf84fc8300411121f933b9f857b43bda0bed0bc785cbc15be0b3f067f85b4c13a60af30b2e8599c3cce0d67051d878ec2e760c3b0b5387f9c114e1de70f3d912fcdabe54bf0ef7827443c9a0cb10bd08f9a2a97f439f1d8a9785a897f0b5d069182fe42ff240bf0b868223412fa16c2a05fc30041a461691049895e1c3e81773f8f8485e4c8f3e1725045283294154a0b0f0fe78257c2bbe1fdf0ec494b7c151a0af337779167cb30e7e8d2f9591aac2cce1e6706b382d9c1a760a3b0f1d85cec11761f7b046387f1c174e1fa7060b8245c162e1d970afd8229c3bce16970f3d8771cddbe443f0f4a85fe4c87f7a1f358f510fe3f2647ef0677824b4d23e375f2eef82a54b7be0cd3236f981bcb3ea0b190f09827142b260985250a56f7e18021f932916820cc6c123dd10ed085a4490cd5ddf860087e4c1aaa485f0fa085e842b420cb123f285f842b22083304379e87c143a25d33c478587addbf0855069291fbc3d3e79e1067751b7e16ba0c9d0b09835b43b260bfd33b254b7ecebe1e550f4a82e5410aa17f9060082224ddde459f2cc391aac86d616670f338359c1a760a3b0f1d85cec122e15fb0ef3879ecf43e405eb3afd207cf2be2c01377792412d6bf0889058b8325c7ad20a3b045d831ec3df65ffab6afc599c1ace0a3b0b9d830ec3cf6445ebcafc2c5c192e0a3b045d831ec3df67beeb0afc300411121f93041982c5c2e2e) (ReplayFast.packedGroup 6 0xd46cb28c2d8417760d3b2355834bc2d9a637d26d59e364d445ea51e5509212b54a316cd06979661c8d561667069d828ec1a8e08c7058b8e35b04a30c0105ae82f45a7c2c0510fb4823a417ee1fcf0b57876bc3c5e1e2d0f12827e4848e985105fc85b3c8e8e49c6cc28fc1441a4a0b250ee7acd04139df051af0b85b3d40a20be52fea8773b40a309d13da3701463e12af910bc48293c1a9e1e2504fc97fbb5f230c0105aeae045572216d50f6a8257c157e6d2d0f12827e4848e9b9129a3bae4337230bf975c8d785c3dddab91f34885f1410aaae910f16a484547219391868d82b2cdc99a391b0729e0941a76093b0493ba6453b230c01044487e4cdea648650f4e85a7410661e1d0464823ec147617bb063d85ac41562492535357a64618024a1f72089e01b13230c0105ae82ed4cbe9d19184ac8356419320a9937f27064618020b5d342395254176a17b53e8685bd35d23175f043f827e41a4a0b2505cfacd04163de6918f12827e5aa22b5110baf821fdfa2209ef05fc9091c1002382929a19108c13a20d3b05838231dee22e3117c488232c2d961ef30bf985e2c17160b090b84833c59bc20b9f0b78827c49a2a0c7104c07e24618020959372682c64173e0be566f09a51c3b420a3b0fa0823ec3ff61e87058b8765ca1ce0a91047cabd0419621e232e169f8952f81f7118f8485bcc3be654c10f7982fcc19e2098b0465876ac1096cde104ac82e7c1a8a17090b78832542d924d14c988d7b6cb2f5e311868d87bcc131608cb2fe17f446bc2ebd119d8a8336c2db61ef305f98232c3be6f5118b8d89d1b6a231e2d3f5a754470a22a5115b0885d7b4a2342475b08821fb0a23961105fc85fe5d222bce110f47a4476222174d78889785d1c21f111b02985d7b62231f090bc9b38443e4a0aa50f44876242ca60d530677821bd84222b39213573847ec228e11db08827bbec23d6115b08c78b4c0a5d611a3d5879bb2c2347c30baf821fd0c21c611b3c69b3b30c2308891c14921943d3a169d1ddc9d69caa5a08c92f0b96794f51a09eec908d4d0cdb25e2118575bf0442dd5c211852d8796df8231ef305f985bcce2d59c1186ae85e4c168609430b2185d6411a61fdd044c9a013c823161d068685a4442a24bab067a6e0461aba179306318298c2cc615bf053f878b4984617c5042a827e58021a0118ef8821b380230d2505928297c153e85e1040fb9f84db262129058e877c410da0d71117485fabcfc320812e12834ec3cba095d04938239c163a17ed3423835c4116a16ad59f0dff942f59d3e186ae85e4c14eae9e106318298c2cc617530f5b8353d5bc1ede18b1691aab5bc31e25298b7378613a20be51b879a51cceca0a3b0f09928b46c11c5e18bd087d030bc30ae54cf07e786d4960c84dcf0c2c24c1861f44ccf0c5c64ea21e9e186ae85e4c3ffe8f6104c18560c3b060b830fa9822dc156e0a4f0f2785abc3bbe0abf047f82ffc3eba0add05298254c3dfe0a6904fcb3384f10217ef0f128200415e6e2e10ed18296c3cb61ef305f985bcc3b16166b20f678b862e9a0acd3b17855fcffde5beede70c296c3cb61ef305f985bcca48dcce1855cb3d841a2a17150f8aafd8571c1e4e186928217c2e320959380087ee371c3b0e1046682b342afe6b3b0bfc82dbcd47661dad870c768c14b61e5b0f7982fccc6020acb0b35933937ec3174d0ed18296c3de63c5b318073d863c4a23f0c7b0c7ffdda8209ff0eff85cdc3e6e084f0627822bc2dbe1edf0f9f87dfc13f2cba105fc85fe5a7420bef06b7877d506c21f1521cf8ec5306c3639f048a82c55d94208250512b258419b60adb0b6d87bcc2be60bf3046582f2c14b60c2b0b8dbee843c8609e92c288bf042b45c961cfd0a1185a4c2f66170b087c656481e16186ae8796411961ef304158346c3d3626c10fee8568c3f729a211fd47d98610021ee9042c8260554c20b1b149d857cc1856ea610ad1826d5cc81ea618f919923354c30d5d136087f742b4615b560a07498610020d5d052d8796c3de60bf304158346c159626c10fee822643cb20a790fdc87ba43db20981202182d45df022048c230c35742eba1e4304f487f544792bfa10b2d8796c61d215f305f985f2c159658510f2c85ae43e32fe80dfd0d27bde88215a2cfd0c5bcc13e61ff30f79857cc101608cb064d8296c1856089b7dd087f5493ddfba186ae89b043fba15a3044c992343cb1cba1f390a8a85274217c575a074e863ffedca0c9d0c7ffc3c4a42473cc391df412fe174d4ad09196d2f825e170fff82fbc13a296c14160835bb2b430801060087c243ffe09955ea0823ec19f60afb0b7d828ec3c760d3b0b9d831ec130e093b04439785c17de09d10458856442d220d6f046c87d041af2172104cc82c643f3e095926a6b8b042de208cb0b65821243de617f30b7982e2cf709caa18ed585eade5431ef305f985bcc2f161d8b27fe68a863ffe1d950bca82a553942dca1bcc3825fb39431e2566507b286119a44fd66a073286179a6b5f044487e4c3ffe4247232d831ec147608fb0b839785c17decf2104e8a0b0410660d6f2873835943eca0b190f8f8232412b216e90f1485b2cfed217f3162082e2dfa81cf218fff82fbc13a21e232b35a0b0411b1e7218fff9e61c12fedb2178a082fbb7643171904ac76c863c4a0801060082d743ffe09d105e6b6884132a17950598af50411f60cfb057d85bec3df64247051d878ec1a76173b045d8321c130e08e704438325d4c4208d96f10832e415d21fc106ac8c6a490ce08cb0b9082e843de608f90b798588c13020cbd0f38828643e3dde2185ae87e4c3ffe0cc30461820cc197a1e23047c85664bfaa1f9ed310c30041af20ba1243382304eef5da21f5a0ba88334431eb520327a8863ffe42474160835bd2d82e1c10600822243f261fff501087a1c130e15870ec3828ec3c760d3b0b9d831ec2d8e0c470b8b8231c140e0cb1362582f0413220d552433823243b420ba105d48567410665fd506b287e7c140a1ec4d010c3005b78297c1065882f0490ce))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x849046982074fc299b09c584857e413ee16f74d0462c2610021f094184826c42b62178905278353ce91983098bc9b3425b212175304fb8789542e24de4e684c35742f2615830ec185bdc3b460a5b0f7985bcc3c4ad208fc84cec5467e293d0ec84f68243e2ac1090be687735381189098b7987fcc3de6080b06358296c113675e4e084e6825cde2ee094f046f8263c5e0c2d0697678262f9a2632f704c5e4cc6fa86090f798222c14b66a230fd18292cb49a094317b8618262f160cdb79e86e8262f9a1e2eed04e2825341317cd0ee687ddcf30e08f6c504c77342f9a9c095604748263cb60d5b05f98202c3b161e8b5e047f026c75617a2de04c2c2500121708ce04c5d7c938608ded604e4f443de616f30bc58336c762af3d145e882efb4813d1d15404a47c3081308e7048b9ec3370130d5d0fee9010c3dfa3920d404c7c242f261f25065282c3c12be09df0bef825dc2bf29ff0c004c20042c620a3106608a6a33fe3d5f10baf87b34f30e08df3bfa91aac1a7609170f1296ab5bbe293f10fba85dd45192f3f106ae99d942efa1fd50fee7cfc611262661055e9580b27e30c6b0f35825ac3de617f3040585bccf0bdddf185ae82e4c3b267dd50689832f413c6b5f1e2f88587babe308890f12b67c41a768eb0e2f8c35c42e12098b1e68adf43b3e308e7048b9525417261f633eea90cac2c3e0d717cf0647c7bde20a4f06a782edc2bf21e252ff76fbc63d9a5202ef78c789585e19ef184e38259c7cc21e5d044487e4c9a4637110b399f813cde308010f8487b34d3fa23d137de9a23461e6163106448d6041592521f0f0487c8413021f51260a827cb85e30d5d0bc9a89c418c60a630b318798c16a615bf046e85b7418a61e5304fb857e41002bce150b882dfcefea7b8b2355834ec3af60927048bacdc414fe1ecd49e887bcc2de6178b0fcdb9dc41302d1b155b88562c3b161da30af982fcc3b360a8b28a585d0bcee31f09146489f4445621f750494859ac10920bf33b526adc7a3626f650ec58b5446ea1b371aa4a90394dfea0b9357388345532e20ccd3a8297cacb30e16670f33828ec3c760b170afd94c5517620a5f0460a1784904216e505849a1a4d33d99718400a4f442f461ef30b7987e6d4ce2098168d89bd9476a1a1718b66a4f443de616f30bc5a3744d4462cef2fe16b9c6efea46ab2a4a834ec3af609172072a19c41725a6719464825c4b3998671ba8297cacb30e16670f33828ec3c760b170afd94c5517620a5f04609208573c1a27186ae85e4d336215830ec182afc3eba0add0b7b857e5f762087f5e70887a43b460d15675885b341a76157f371890bc4ff324e4b0ebd8291c118e08e7048b90394ea0a5f2b2cc395254172616670f33828ec3c760b170afd94c551762085f04609208482b6e2c10bf782dbc3bf260dafdd8c7b343b461e5b3afc82fcc51924df8e5d8c5b04ebf98bb186008222416ba1f930fa085ed42b4208f50b1a832f43ffa0a1305a68253410664f0d0f4e8783411661ee30464823c42c51a5b18bc58212c3de60bf3046596533b3631ecd23be666c613f2eeb0f4d8c7c2410921fe11ac087f44199a1f50e8d8c20043e121709058487c8415426c7b04ac82b25c6620acaf758f5cc42eeeb6b0e758c22251d630afb04b39fcb36d6342472f0b820041aba0a7761589d52ccb0ef2b1058495304171609810bf985b2cac29f2b1840090d5415426c7b04ac829c47e1dc2b18400859dcb1f60d5d625885bcc13e654c10f79857cc2be20d4b046587d2c1ab2ac3104ac712c610020d5d7188826042be20b090ac582e2cb0f615f30bf99ca8418ee0b4b0b65879ac3cca0d5904ac9b93410321ea10f3b85ef417ca0b7506aa90bc43eedd731de709091de66267ab28e5a4f449b5645dd331587bccbb9616f379e8a2cc76062c330f998c33342d9ab0312f0bb0cc3c6630bf3054587f43866308010f84835742f26aa3104c58562c3b160b8b0f79857cc17e617f30b7982c2c2e960d1b0fcd8242c16961d9b054585eac2d966e4d06ac8256588628e31050082b0458921ee90f4c87f4415fa1f510ad185ca42e860933064a638c610020d5d0bc9961ec130208190b4c822843b7a1fd10ad182244184617b325e46a8c610020d5d0b8482c25186216f304f987bcc2be60d4b046587d2c1ab209590f6082a85586348212cbd9bc5b186308012fe182b2c17e60a8b7418825c5a2a1c431840087c241542098105609430c3fa1e831840087c2415920c7114d487f43606308010f849d52d72a2b7d10b8482c2414e21e71363d82604404216f30494834a43de673c8dbe8c262c17161ef30bf985bcc8ed5c7d1860087e042c82093f2355a6f461a760bbb049382d85b3a18bd1b44696ff3e7a3179335119fef457a593d1840087c241116098b0b18828c42e120b090564833043e42092910106374613161d8b0f7982fcc2f160a8b35116974613c61ee33d9661746199a0d511f68828c3b3a30c0105ae82b542daa0cf50b1f62746a5a65986f8e8c5bd513220af4e8e8c300416ba17410bb487da411d20ce905fb87f3c2d5e1daf0bc08290410ee15f90f12a594529a21e9505ca9091dd5a25e175ca885b3c3bf20ccef568c273c82f2c2d10b6791cacef0e16cd0438834bc9ed61784e168c2ae4fb5251cb0b66aa9441a5e1dcf0f4e87744b30ee2c10b33833c4634194d1a123a8d4561a2754b2f0ba15442d9e1dcf05f2835542d8e0a3b0f4392a9477f9b0d184e7bad4419cabf510b679de1c10e2d6510bc26fd463e12081505f283054e9d21dcf2691833249a9a0d3b33e8821241a8e0c990b788a1d4a982087171889811bd6a3088906aa8faa482f21ec7143a831243c76157b0fb868d46152a915104e79d52d72a20ccf05b28dc441a7608c742a88773c3d8a0cf105849530417162351270a615469a9a7b6b71a06e5462dd20d5918d49fda411961e710f79961ec2de64ffce8a8db1ec130191518fc9835943cca0ccf28e585b341a5e598737e58599c14760b17041996c7d6ca31e2305bc759469dc6) (ReplayFast.packedGroup 6 0x28c90b79b19233ad31f210b047b5a61002a5690f84735a6162e0c97051d822ec2cce1efb1dc09661b4ad308490448824a419821608dcb4c33b5cde1d969844482bedfcd1e9698577877bd92d3616b2355625a62efef169844482bcc2b261617048b828ec1a7608fb7f34c259cc2d63f80ef34c34542e2a1f151d8a900a42db609db05f98202c3be6a4c8f334c7894cc55a669b61187c238cd30c834334e69a43edaba69d624a242551919a6986b982dcc3e2a9d48e534c35742f2609dd0ac18760c5e6617eef134c7ffc3dfe15ff6e34609a61906b868fe34c3574a3561792ee34eb3245866ec69868d85c6c11361ef305f98202c1116084b0ff99a88b48d3ed410f7b711a7da820d76c234c320c2c7df869f6a0857db70d308b70f5b969f330d30b5d0fc98218c12c60d6305b185d8c2b5e09bf061e878f415a69fa90b3fafea61906dfa98676b4f833f5308897654b8ea42c4e0927051d834ec16f608fb0bd3859ec12ce9ba94d94823243caa70f8cdd4c300411120c494e5487e8524021f310f2a830a412b9e3a9844482bcd63520c497cd4b96a43d2a085505fcbd6a41476161722527d6a616f609070ba39e49c1011e5a99780834ec3ef61fa74e547e6a6180215814794bc6a45e020d3b049d87f1daa51f1a9842a9129363530889675485aa43d521e5d04b38359c1a76173b048b879ec156208550ac973aa6180208890464823ec19f60afb051d878ec1a7617bb063d8219c2cce177b049d8797412ba82a90ac0829843f429201067a87cc42ff294a8c154c300418121f410f36af8a3395353ab06047b2a7b6520af90f2a87a5410aa1e256254b92a329530d0d0fc8792a6894a5d850b0b712a7b1520d270b9d8345c8949d8a9e7948324541520d037f1482bd4122e0d3b0b3d8259cced61f30d054d12942c2e0917051d834ec2e8e09670ae29ce6c8779cf29a252a3ca6180216170f0b8245c14761e3b069d830ec2f8e0967749487d03b6530af3569466ca6111216270f138249c14761e3b069d823ec18ce167b04b382324156216b1248b856a42d220d1d062e6b4a65e020d3b0fd38245d12524fc2ea94c30043e82b929055885ac410c2099127726e4a63cf6173b06b3ba4a612ba161d0f9a8c8a3125317c57f14823b413f253ab2423784a61212098b0f798346d0aa1fe29868187a4b7c530cf50f1a834733c530c010b7a82bd42c4273aac714d5255e3a1f62985ae830ec3e7664e5051d822ec2c4e0ce72a4a85bd415ea16350501832f3545317a5053885824e0960c84d914de5ad8791d229b950ab324ef19e229d8148357344530ae50b8c8325410ca0ba533e8770a79f9286c8ce14c2d0d8c221fa2d614c5e4c2e320ae5064ab10a411a644850fe1899c42b45c429948083194a651f82984008357415fa1efd0b4c94194ef4a0d750ae082603605316f328329d0243de60afd1490700a61aba08cb056587bcc17e60d1b0f2d887a43fb9cfc9864c827c4dac9f7c98579adf262f9ac7c8ebe4c79944222432af3e4db9349c2a0a1ee3e4f3ac49f660d3b5de4c249c11cec190cde4d83941a76093b42e472f2789921792c5e4c7c242f261e1504f28579410925993046970f263f4636810b218250ca429ddc984009c9541ab9edc9846582b2c3de60bf304e5820ac1a360cdb0f2da7044aaf1c5c98482820130b9309273c12a7643739328210fa87672612b28f8906ac7a72615e6825173c4727263c2a9708c4e4eb3253c11f1c9cd64b032410020d5d42e8828c42ca2095139a5a1b243de60a5b0bd198a943b860adb04ed87f742be6080b2a7e85c2c1496ecc8c364c20042de60b0b0bc5bb3233593080105b98ec54d7ca85d1066d82b6c13b61ef30af98202c1116170b0525828c42ca209517664fa6c41301acc9b1bebb824762a0cdb04ed87bcc1016088b5264c292cd445c4c98bc58292cb49a1ef304058296c13b66b24d464c20955e91c8c98f8abd524762a0cdb0b6d87bcc17e61df34fa47032611161e8b0f798202c1ab6fc08cfa4c222c18d6bd48d7a4c20041aba472b34fe9bef57a920c6b0535859ac12d677a50f79857cc17e6080b0ba58346c16961e5b0f6587e8d0692175d0ede8796411421e98c1a4c3574c6b26ae4dea4c7dd540921774cea4c5e4cf1b267ab04699472cbb95f549840087c243d129c090baf877d4b55aae4940a487bcc2de6ff89632482b2c3d960bf3040582a2c12d616310b6087dd342931dab7e0885eab02931e0b04458232c18d616312672822435c9378b1632485bcc3de608cb0635835642eea09e95c04719261002ff8904c082b2c3d960bf3040582a2c12d672f8c524c35742f2615830ec18293c2dee1da30f2d8356c17e6080b0b3587a2cccca1f74d624ca7448efa78d928e59772c7629d44985328df4328933ae90bd5791262f22b048d224c5c6412b208cb056587bcc17e609cb041585eac2eb2556ac424c336caa9a16dad824c587416ca1628c824c5b6c17e646acd024c20042c62cbb105187fe2610020d5904aca3e2415160bf30b359b2b31f1308010b18976ac1461d7898f7985fac18d9e789840085e4d6e1217c5042aad6242ea60d4f04fb857e41a4a0b25052f82a7ccb0efd892935826042d96244568d87f6262de61df32a6087bcc17e616f104c58212dfa822380dac4c27e5a512174d6758834ec148e08c70f84b4625d31217892ff77a62793120977644472627e3120b255af87c62779c242477998746261aba17930ec182e0c3ea60a4f0b5787d7415ba16f70b66855fcb30e166705b3828ec1176bce1058b8771c43d20d15727083494164a17ef042f8227ccb0e482171609836c16ddd28986ae85e4dd91215830ec18293c2dee1da3052d89fc5a411ec89840087c242f26e889045283294161e0d25059287a7c2c3e7b6b32c38260413e20c9938bc7a226bfded0896444c3494164a1e7759a0859dba113ef097c84a4f45dc121ef30b798346c19b6d2091410a2cc3de13f90949e887bcc2de6d2097e046dc274812174d4d8465c263e121793064a85b943dca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2294a9ccec5419b616db0f7982fcc1196f510dc9cfe0a5edd1d9398f66b24e5d2730ced0641ba723927308b7042b8320d62730aed67ec744e63e1217930f928229413ae0b0f0fe78257c13be8e390baf87db55dd2e9c8c71cd1f0c12eeb2391add8346c11361ef304058222c13161dab0ff987895d4730c9504d1823b578118a398f12823b529d1b2398476ba723a4731dab0bd587bcc17e616f349c8608e61aba0cdd2f256f0e68b261792ee1cc77d5ee319c398b66bb0e7dcb2ec691add730e77072162ec61cc262cfb7ae9e8da1cc292d9792080b04ed8ec53487315f96e34710e73ad21f50c21cc78245a968fd8dc1cc20041aba1e690f2b877dc1906d038c41cc7c242c622d811a77740e613f2e038c81cc35c58071e0398f1282bb4c25dc0398b849c12c1109ffd9cc34857db7fb3dc690ee685dfb3fb3afd90416821db5fb3dc691f7e73f6617a2ed40c7ecc20043e1209b10ad8afbc4176de7d98447820bc16be0cdf0616827b5d631dbd98ed585eac3de60bf30b798762d71d1f3d984e18768b67b31fff4eec82bdc3d9ac668d1ecc5d0c137a218ac1ecfb5a419120ac94eb4a1b233bb30bd16fd47b7662f260c950af28234c1a8615a33c2889b032bb317933cb5a85243f4617a31b4082f0d93b23e810499b00a45e51c9d98bc98234d20925214d8ece7b6543b20a6958f4afb6343b31fff0fdf82b35c4d28ed8df6cc7ddc15da73e6cf6cc7ffdadb21fbf7b6ca3b67bf520af6fb6cc7b343edaac48eb6cc29a41002c6d90fb69e3eb8db395e90fbb61b6735b2aad95d6cc7ffd6cb2097ecd6cf156515b2aad9fbe48255587d18ad98fffb136410aa0c55772c82bdde9b2dcd9063d828ec2ece8e28ee6cc2ac42d62a7594f1482bec47065494fa6cc589c124e0a3b069d823ec2cf6a758e26ce35642f261fff58f482bdd36b217670473828ec1a760c7b057da9d6417f217f905f7835bd8422a14905a18568c3f86769f12f28332ddb9208d30af9831942f9629892c2869d6618020889055885ac43da20ad11e6c66d66a92af1d10b138249c1a4e0a3b069d85cec162e167b068b9b12c17261d93298a823b4bcea0ab10b5887b44f3c98d598fff825549c960d3b057daf50563d20af6e2acc30ec12761f3b051d834ec117616270b0b87c5c19ced159062aab963a2b31fff7be4ab964164a0d250f8f87e7c3be20d710476b84a3dcb316cd56646b96616ba549536259f254c9c9b659dd2c9b12c3c4a8659062a827e5e4b1865984fcbaa652731ba59858b87c5c14760d3b0b13824ec11ce5d8af92cc78943ffe93990592834943e3e1f9f442c9353538b288491d8a6716610021f093db5b4644159616cb0ef882fcc2fe617ab05c58582508b31e7105388260410920c990b729c5e41a0a0c94c42ccd6ec2e060d1b058d85c6c11361ef30af982fcc1016098b0465876ac1956084b0b6d87fcc762adb990b04827c42de26fe51620a1e6614b217a506a283253b73308010f84879c414e209810424832648e320b05052c64e67ec524e4b069d859ec15f609c7580c87ffd4b328919057b9411c17def59984769785b6b3316833ef282bd487ca0d16d2ccc20043e120d5d0fff834542e2a3b1520148336c15b616db0f6d87bcc2be60bf30bf98782c131608cb05e585c2c3be6171b0ee589d1cdc9a0bef0fac825641ab21f9f6ee487c7c6f720af762f4a69a588621ea3604c7aa6610021f0906ae87ffc12aa0c552725834ec15f6bd41057b878956032c5e94af4834542e2a3b154d34900a419b60adb0b6d87b6c3d461ef30af982fcc2fe61e0b04c58232c1796170b0ef985c6c3b96095906ac89d1d88621f59604cc58243d8209810b4c822843fba1fd12c288adbb9e330889055483023ee33c71971f48575c2e1e0d5f04fcbac638e3317cf059782bcd07d2c969062a93eabd63308890fc987895c7d217250b5287a94134a15a50eef820fc3c920af36e8c6f466134661caee8cee0656032f4197f0c952542ece08e7051d834ec2d8eae19730c8355512320d77788c82fe42ff20d1b74b49ba7c18dd8919dcf4a57a3e2331fff06bb82fe42ff2e9690637b8844ed8a7baaff0cd99ac124e0d3b04e3b38655c3308ed212373867cc320d550546a57a411da799f06bb7986610021f090592834943c3e099f06b89edac9a9ad191066582b2c2d9615f305f985fcc2e5617ab610cc2e2c2c1209f10b7882604109215e90bd2832543c8a0884fa0cc30ec3e760a3b045d8589c19ce54950b7a878d4f555b819862a8595414d24e4b06bb834ec2b0ed019580cda4546b75d019e2f4a57a41a2a17151d8a900a419b60adb0b6d9932d10921ef30af982fcc3c3e099f04c58232c2e161df30b8d89d1c12b20d59057782c6415d2c43106bc858242ba208711dfe8d3642f09e3e98579a0fa587d30c55647460fa611121f933bd5857b412ba166704b3828ec1a760c3b0bb38249cbb1595e984769785c888e8b30e2f4c3335e39185e99add87894d229b9e98666b99a3b3d30c5d04aa82173d3d3098b2b528762b93d3174d0b66acba3e3d3490505c76c7a62d9aee08e8f4c333481a591e9bed582323c3d31f09064483145e9d181e9e9f082edbfdd3179306358e4e42cd59ee996198f3441115aee9864185d7b9dd38ae90fbb63ba615ca1fb8fb74c336c15b616db0f79857cc17e608cb0fa585c6c1ab209591983a7da43d31aae98afc8dd4395d30d712ce662ba6131e175f44e46cba6ed560b8ee974c200413020891045087f4385d309e90f7498953f9d308cb056587bcc17e609ab0bd599c1399d316f33782827cbe9d308910fe86d3a614d2538536c9653a61a36089b0f798202c13161ff35c74c200416126b2d0b847a3a61ae21df10f04723a69c960d3b30b57c3a61802088931c5876d4a75658933e0182c4c2b4216a9040477da6104208f4cfb4c20041aba1ea10b4c835d42f7a1fdcdbb4f29a43c4a0c83055cbf1a414b6165b0f2d8356c3de615f305f98202c2e960b4b056587a2cdf55d3698f128320c19da93f149e887dd43de6) (ReplayFast.packedGroup 6 0x93d1719c8f36c3de61719062c85c542c564445481c74b16b30e1667051d835c4162e08ed74e485c25954209a304c582e2c3de617f30415858ac115616cb4262aa5142e328ee8c262e102481ca531505f1a0fe410bde8c5855c82a34b30e436b0b338799c125a0a3b0f1d835c5e1d21ffb0afd823b5d392170904c58762c3de60bf3058585e2c1516dd4504d1bf515e3f21f09044485a541a4ae14569a2a1b241092172106648282523d1d3458444878a42dca08c97528b912416ddfd45860085f0411e1dd458600822242c620a3128a585f8410a20b6f0efcbb1142d2a0d253c9587d0411e217217224924543ea1e9458b66b32e3528b0d252a4a8217c2f3e64cb71f48ec5502f1e14586928217d828bdf797fbc605163c2a16e5552287c24190a0a710f388212440429a450fc56d9161aba17930eee8318c14c61e63059283494153e9245052f669162be60cab67e46a9161656172b0f79857cc11560c8b6e146491611da1df17ec4ae3a573c2aa2904c585b945aa62380f622c35742f268e850eee82f7418c60a630b318798c3d6e0d4f4f42827ddd2720a7f49c285d359d6216cd37189fe641a760b7f0ebd8239c122e8409207294a54b30e1e252a4aa27442cce08ed052f828ec9db68cb9433882c5c1316158b05c5878552e721ef30af985fcc153e178b045585cac2d96db99064264e17330a0b7f0616a7bc4efea0d3b4204903943c4a89d104768297c9db68cb949e8877c43b161ef35cf082fcc11560ae50b7282a2db85199858f12b32e3d30b8409298a90393930b0b5d0fc9830ec3e7664e5051d822ec1a261e130b0b8339c197a7de5041967a168f86ee85853f87db55bc1ce858ef8ae7831d0b080106aebcc15440a0b550baa87d5411aa0cd50beb8323c145e1e5f045f824043e020cdd0f6eaca1613f2ec8505bb91f0c147e0c830f12a7213f90b1ef30635833b416e99c8585769df9bd90b0bd16582878fde10a0c2d4f789dfd41a761e255242c23b5081240e50fb19661cb39a166706b8828ec123e0b174b9c7c216147e64cd0641835d418d60a6b0b35825acef4a1ef30af982fcc10160b0b0bc585d2c19b6090b05a585cac151617ab0f2d87b2c762a0a310b1887e8c9fa61e2521e972c163bea16cd27a97cc1610020d5d0b34879a412d20b690f2b877dc179e0c2f0657b30e48f861fb70afcb7814125e17cd4f78834ed081240e50f1287d8c17c60a5904658332c15961ef30af982fcc2f1608ab066d85cac3bb617ab1d8aab2e42b9e432b22e677816185a9ef13bfa834ec3c4a840920728296513a208cb0b658573c3de617f32cc2877c4171616710b047a8162d9a1e25052c8232c15961ef305f985e2c15167c22d102c27e5840b0c0105aeb44e5fff20ad50b6a87f5c151e0abf740285d353de20d3b0493ae0143d9a0acd0bbba2804127db8058b1f823d41a06b238f402ec8e41a0690054f78834ec124e08f5423464016105a17770ee6824fd48722592fffcfb7e412ae0bf70b57aece3dff39fd95d046bfe619061e2f5f04878b5d8720876ebfcc5c64f842ebf904aca2125a472c211046587bcc1396ac28f5fcc340c6b761d93068d87c6c17c61ef30bf98232c3b560d2b41fcc5c6415ca1745052cb17241929edf9f99cb5ee42e9a9ef1069d824ec3af609270473aa7e573f20a3723e18215b73f3873923e182edc2deebb38d4fcc5b34199ac73978fcdbfd5081240e52a4a87d8c17c6a0790400830042f261fff0f12a93e4149e09530abfa2744b30e5f2b21b58217c2cce1e670ef8823b414761e3b058493b6c162e15fb04c58562c3b16973945d887bcc2be60bf3044f82304104217eb0f0d8242c2e560a8b06b88260411ea4d6b045ab87a455d1a4f9840087c241abaad796fbcbfde4136215b105d88780415129d790ac5857cc11da59cd043596c342d7a0a34ffbce57a5147235baefbcc20043e120d5d068a85c5413463b1520148336c15b616db0f79857cc17e61e0b04c58232c2e161df30b8d825641ab29d796218858243d820981045085a643fa21fdd0564827a5a5d19d798400a65e43e11ad79840087c2552f209a31d8a8336c2db61ef305f98262c11961df30b8d89d1d32f309b10ad88582352f3f1790ec7ac065eb31f179840087c2513a281790ed88243c15ca79e0c0bcec8e410020c010f8485e4c114635bb068d82c6c2e36089b0f79857cc17e6080b06058222c2c96160b06158212c2b9616db0ff9ad1e42fa20a510f2882604109208c1063887d042f4208f50aea8770418b21ee90bac9a015a89208d2da3cc200418021fd1543c87d042e4209810ff082044965a17590f0a831e350f308010460878d4130208f50f8c857c4116a09a0d03cc20043e120ae10b70878dd13a21e250b6b87f443be208ed05458bd441611d7b9840087c254e72c73965dc82b842dc208b75c348215c18627679044572ee610021f0952dc826c42b620a4f71dcc2c0413120bb741dcc7894f1b2160905188262c3b161ef305f982c2c1a360cdb0f2d8d6ed1872b9c8d2dcc7895a371c5b98f8485e4c192a09e50af2a2f24109208d3068882074179208ad0b06746e7967216f760dcb32e42afdc1b986169dfd53de20d3b4204903943ec60be344e88217c3be208ed22238f36c1a2a17150476a4f449db60b095cf087bcc2b161d8b05c585e2c2c5608ab0af982fcc2fe608052dc285cac151616cb6dcca3e242d09ecb9edcc926cb5973c9c92dc2732e611dab738c65cc23b571d1f4b98f84bb0e4f1b2163105189472cbb963b15705c8d6ec1a36171b0f7982fcc3c16098b0425bb5a46b020ac92825782e610021f0926d5b88a5b39208cb066585b2c3de615f30bf98242c171683d8db9cd3b6d1ba2b8e8cb9cc2d754ba21f92d39cd1f0d8e730a37439cc263c10febb398f12b2ce3b67317a30fd18590c1286626ce59cec06564718b398f8a94e6be6730a756c9ca09a5d2719339ca9ca5763c673fd391e6d8296de5421e5afe9cc34543f72082b061587bcc2be6098b04f987e2c9ff9b539dc9c83563aa73)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f30b95b0863e72b0955062a829a511caaa64f1cac300416ba1fff056a85b5416be0b3f0f9f87e042c82163f7a4a87895452a17773696829a5552a0af344ca87bbc17f2c205069282c943b3edc25068f626570d2aa2050bfc859bc1686fe950681823d4c8460926ff4ac5e4d8422a14912f29da7c2b4608cb066587f0c3de615f304698346c2f960c6576ec61a561a4a0b250ecf8347d39ca35bb6bf26aa56127eede1069d8249c11ea0d030579b8a5611da8250d14ac2f4538729e0963e8a6f459929dc95844487e4c2bda1ded6cf47325612aa616ac64afac6419bdf49584b987c54762a0cdb0b6d87bcc17e608cb0ef985c6d3129d895c08aae453312b0b5d0fc9b5c542f061f8304218d6eda12b27473726938541ab209590ff78317c193e0ae9058ca845417ca176f0efc8799458c20b38eb8ac2d743f26e31506b185d8c6b76274737269385412b20c1f0b2f953b4163253e724fe91293a62b35bb13a3b1453c62b35bb708a89d1cdc9a4e1506ac82564a9daa115428ab1454e5421f770bbb879dc2ceef0e52f0290cab8a2b9ea54d346145614d242a147426e45610021f0978e4b79a4c39616310518bb5a5d5ca0c890564b10e3c22b0ced2123684561002c2e906ae6045610021f095e8cb79a42c620a3176b482b246b02478afb0ac300416ba1fff0fb4823a419d20b570ffb820bc2e5e08af0f5782ebc1482bc150bb6a08543c4a09ed0f17b3f64848ed9b1043b60856190609ed0f176f0563e12efe51add85c0c1a360b1b0b8d8226c3de615f305f98202c131608cb0595832ac10961ff34ff2b6f942f8a0d2505928773c139edb990b0485bc413e2084937f285e9414b20945044267f962e9aaff8f7f2fdf942e9aeff8e7f2c2564dc9ab538fbf2f6f9418aab238ebf2c2b942e32a149148082564192a08cb05d296b13b7cb0af379f282be42bf28e850534821dbe7cb1f9370f2877d592d20d3b048baece4132a1655053487ea477020877177e823ec19f61efb0f12a6b94199a1dcf051d878ec117689656bfc8599c130e0c970b67835e56ca20b79041982934143ad9e8f0f2c34bd387208770534aece3fdcb1ecd5574a7ba570d19ee58f66b4da3ddcb0ba362dc831945d918ee5869282c941a1e1e0f4e728d6edcf92884905658ec5417e61e5b6d9c66b963c4aca24f572c2004ff1a1f08e572ddaac126d8ae58f12b0b94164a8409069db25a5d28a157ee172e2094113d82e58ff9939e4c6f9bce584259d4b49a999ce5868d82c6c2e36089b0f79857cc17e6080b04c58232c1956084b0ff9bb2e3f1cb08010f84a70e4136215b1058082625077188e58f12b9c93e1cb3b8147426c3962d1e1e4f4e1c64396991a0c3af072c300411121fff69b2857843bc2174906ab820dc3e6e0af30be6823b516722eef1add97f54bc2e1ed7046bb559418ae0a6905fc832c418f6167b051d834ec162eeca4e9b2c7e4c3ffee56504b982bcc11e617730f9787b7c2e7e08330f8b834ec12766d93057bb559738729565dcf4bfde3cacb08890fc9b5695c0cafa650f52826941abe1e4978b2aa8941aed8965de12b7de3e2cb6d9304b0829a41876163b3272828ec3c760be30b6385dec1a0e1f47240182fe415dea66504cf82b942e327c212dc2699961a260b130bcc8d1d3f4cb97a50be6a719416eefc655532cee04c2d61efb069d822ec192eeca50f3b9a45411da45152fea7f196d22a08ed228aadac338cb080106aeaa8942eaa0cd54232a08e42d9aceb10f1f834ecefeaa484c232cee04c2d61efb069d822ec11ce40e542048325d2e721f630476b2ba4123de0658400835743cd2096905b485f3d2f4a1fb777d2c296411960ccb0f79857cc1156172b73d265e963c5ab5a4f3d2c5f35874af30555d2824bc2d9aea051687877e4159daba5e4b49dfd41a7640e5420482f8d13a215cf0ef89b593874b3b8130b587bec1a7608bb04739039508120c970fb1a5ce48b99b5a585349fad3ab4b1fff0f9787b7c2e7ef6a5068a85c54762a4029066d85b6c3de60bf30465877cc2e361fff57528d6ecdb260d5904ac89d1c15ee8f894f52e70e58bd2df78d752c7ffdd54ae6a50fcf7da96151a1fff6352aea95cd4b093b108eb26138d4b1fff0fcfbaa95754b6d93057ba70e5fef1eaa58fff830ec12761f3b56529939414760d3b045d8340d10b216170f8b8339c3e3e973905c97b29611cee984d652c7ffc12760d3b0f8b9b12d930a1f9f047697f53494b1f090fff83494164a1f9f0f8fa2125a4724d4d68c885b2c2fe61df105c585825be4a0a712d32702961a4a0b2573e47fc96705286d8df92db12c9c95df258bc987ffc164a1f1f68c88a40411a61fe32ba675c963ffeb3d90fdf79c961aba179355128318c14c616630f318237418a61e530be682bcdd28a0b7f7b8cb25a41a76093b0ebd8249c11ce54956c92823b49db6b8e96692e4f442b161d8b0f79857cc17e6090b0435857ac14360a8b28a5bdb13b24b0ccd0476b6f649db6b8e904c587bcc115617eb0f0da589418aa3b814204903943df608bb064ba4894a62a0a9f052f877c573c2576b40a2658976c8ae9c94204903941346867144e88785414be684550086a8973872f224e512de364de96f4b8f912f0895e9720ccd60a264896164a84094b9c90393844b452b0666bfde5784b09a35e8877097304a1ef304c58232da3221df11add858241636171b044d857cc17e6080b06558212c3fe6db98cc12c5bcc1a3635bb5be8a32e3104b0c010f84835742f261fff0ec182e0c3c9e16af055f87d7414a6095374a2855fdee32c969069d824ec3af61f7b05838249c174e1fa7047395255ad8a0c551dc0823b5081240e50f7d87d8c17c608bb064b94c5410be1df106b893b6c1612098b0ac58762c3de615f305f9822ac2fd61e1b048585cac10d615eb050d82a2caed64d6b7b6283335fd8a0c890b7283074198a15ad6974857541182c5e1047a7fb1618021fff0f8ea1b2414da1721045ab7da43e81f6c5aa328a3241469d6c5b7e5ba3142fded2c50476ba724888e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff67f287efb681be0e551fa75037ae4ad80d0f12a9295c1ca176d5e70b8c45b671d80dd3fa85db56019e80de806827b415e61e2504169b85b601b1e2550067403763d209ed32a187ddb401bbce11777b6ce3001b0af31780834ec3c4a093b591487fbc8b8ad7f5062f82f94acd5d7f585229ce6c11da6a74d3faf5c9414eadbf4c3fac7895a129fbf5c6eaa8fd42cfddbf58fff827fc3bfe1f7f60fa87efb17eb0cff0b7fa375367eb1fff0f6f82f7c187e8eb4d1fac2d743f261fff60fa8218c12c60d6305e9826dc3b6e0b4f0fa7856bc3fbe09bf05ff877fd23ea15f97a4a85f353872177f0579aa7d773d21e256cb4834ec122efe294af4647d62bee1e2d0534a61a383eb1fff7a9aabbd42e4a1dd70f87aab642dbdaef586ae85e4c3ffe90f50eee82f7418c60a630b3182d4c3d6e15b706a785d3c107e15ff04fcbcbd414d2f134f97ac2bcd11ca1e2504fb823b5d3920d03627a821541a4a0b2510408297c153e0d3b0ef8835c4124e0af50484822d5af12098ae27adfe649c960af50b7a834ec116a15d504b38f9843cba17ed058eacf84195990f58fffafdd4156e1e4f0eefaab643dfdbf758fffb61d412e61f15044a8ec5419b616db0f7982fcc131608cb0ef985c6dd6ea15d705eb8223d1d6a1edef5bac20041abae4756d3aa85d5c6ea1e6904b482963c6eb857562ba8d6ed3aea08010f84a65e59ae99d758670ae1a5b872f2b4e6bac30041112d7150af09408de7aa4e4b0b58a31d38aeb08375be4615d610020d5d062a829a512ea1755066a820dd08c98975a725834ed992a0ce10b2bb4c5418ada1758f588295c2fee168f773a829a5a62a17b6f73acd6ed814a42f113a39b9342c1e0d5904ac938541a1ea1150f0782f94ac0a0c0eed3ac595410aad475613a87ac414ae168f1add89d1c2c1ec51505fc85edb84ebfc75041bb1f23f8eb0c010444adf2419c215e10ef08595d26698c75869d8315d3872cae4ea3ac355c2feec7c8f23ac7ffc2e6e1f3704278313c3e5e9b34ec3ae4ad413f20c010444bded419c215e10ef085d242cae0d57041bbbed42f8a0d25059287b5d876a0ad6f7dac7895e7aa08b16ab28315bef6b1fff6b5ab1ed4109e0c4f0f97b6cd38f6b0c010444abad43d620d490bfb85a3c170295b505c7b76d42f8a0d2505928343c3c1ec3b586b8a0ed611da1df1580cb84a3bb6b0af30f129392c1a7609670f8ba55942f6e0a692482656d63bea85b50534a70e42f6d85b5857987895136a0d2505928343d38aa1e0ee4dae0b951dc989b5a7259fe65e7aa0d3b04b38797561ca17b705589f78c189ab59934239291c19e9aeb5c75aaab639d6b1f4d5e1c63ad62e1e17cf06afa3753ad6b08010fff8320415020a570aeb85cddb8721e377be4829a56a6a1e250b66a14d3e56b1e370b66a6f256a6992b58fff82be42caa1e55042aab2d419c20a570aebadf242e6dacb58600822243ffeb7350f58825241a9217f70b478313c17020a490f129392de7aa7f99069d821ec12ce1f170f2eb82d593d29ae4f05ac5edc17f217f90b078303de3d21df505a187e45fd2a1f3106818313415e9b7358fffb74d50e6a0d570be7adf243e5d87358fffbacd43e6edb358f6fa6cd62e7e9c34f59ac30041112fd350af0877842e920837499ad94ac126e9c39062bbcf543e61fd35c6ea8357d8f91dd358fff8595c2e1ef7c90427734d63c5a0c575a9a7d4d62f9a8134da9ac7edc16ee085705db827dc2dee8dd4c29ac20043e12c93504d8856c417120d4f71dc724d7626a1eb7789ae239413edb135840087c251baa0ae10b709136410ad81358fff87bfc2bfe1737042787cbc2dbe173f0fe682bdc2bf2e234eb1ac34542e2a1f151d8a900a419b60adb0b6d8276c3de615f305f98202c3c16098b0b85877cc1496d894f11ac7ffd387215cd04bf608d63ffe17c504fcb2894b8299c358fff87895806a09731d8a8336c2db61ef305f98232c3be6171b1addaeb6538720af7605287ffc9c96a3d579ea834ec15f6bd4113a382fbc17f27204e01ac7ffd75b29c39057b87ffd6faa0d25059287e7c3e3e88597f926df5747aaf3d55deabef5412aabd412f029392bf7abf4d96e6c6ef563ffe17f905fc835bc17de0b43580cbfa53e7ab0c7b0b3d828ec1a760b175f9268f561876093b0f9d828ec1a7608bb0b138585c3e2e0ce7572c637574daa17bf5f6a85f35b92a166704b38359c14760d3b0b9d830ec2ece09270f3dbc755d6321e7ef8eae70e419ee0a6905799392ca92a08550b58a78a41561bed5e76a878b4185a0cf74e1c879fb9dabdc950b33828ec18766d93067b878955449a6d5844487e4d48aa16a50f52856942c921ed30fafa0d542e9ad8d5066fbac643c4a1f096daab83941a4a0b2504cf8787d79cae6191add85c0c1a360b1b044d87bcc2be6080b04c58232c3b560cab0ff9b4153b1ab1df50b66835dc14d21e2545aa9b64c12c2163b0f1d8341c130edb5567aa8d6eda6ca0d2505928267d39ca1e1ee7aaf4d9410aa0d2505928267c3c3ed7e50577827441af21f790b1187e63b6ab3b1504d1b4d9510920d2504cf62d5615e6e355051d830ed86aabbc8f1aac219c2ccee454e1aac34eda8a98355f4aa825cc1a2a17150f8a8ec5480520cdb0b6d87bcc17e608cb0ef985c6c6b76d9c906bb829a43c5a40237072b3153d2ab0af30f12b28941aee0a690f16a895505caaa5570729392c1a7609c706aa85fe417f20c6f057782d0d385235bb04418346c2e361ef305f98592c3b56176b052d8576c109616db77726a9561a4a0b2504cf8787d39ca35bb6d9c8ea449c29a255c64ab83941a4a0b2504cf8787d38abbce506b8ac0658f29cc55a725b9f641a761df56a2ac299c12cee455868e8257348abf4956c2a85f34802a9c394f0476157ff2a1e25782aae7a59672b01958ec7c1563eee0a69659c74157b73290558b0485bc413e2084937f2a1e63ff2b1e254472aab65e72a0af3707283494164ab0194908879dc2ceebce553cac35c58f2b08010f84b48e5a3227b6b066585b2c2be6) (ReplayFast.packedGroup 6 0x9ed4706ae5b63c4ad564ecb6c20041aba816d653685d543eaa09bf50b6828fcc99a64f906ba685b614eaee6ce0b6ea7d42efd816d8600822243c821f49041bb9933dcdb1fff653682d542d1e0a2f069f85cfc13dacbad5336c7895681a0d250acfa91242e322520cd36c7895d4dba4a55a066a9b62edab40ce536ec9b43e2abc256b1a6c9b63c4ad26d8476ad6b324db176d78a6789b610020d5d0fffa71b304db080106ae87ffd50da9c6d8b34879a412d20b6906ab85fdc2f9e0c2f059787cbc155ec46d8ad7ae0e42c5eb86d8579827b43c4a40c377d26a1b610020d5d0fffb0eb416aa17550faa820dc2d1e0a2f06af834fc2e7e0cbf04dfadeb43d9a2bd306ba8f54d1071b7ad851f85f3415e609ed51fab2eb43c4a9c6506928567c2e32a2294a2482563975b1f151d8aad03419b60d250f798567c1196bb20e1d6fd6b43e2a3b1534c08336c2db61ef305f98232c2e36d314fad6c7895fd29b5ad8fffbbab414eac1ad6cd687ac4189ecfd950d685edbb35b08010f8487ffda35a09b10ad88213d9fb28438e8d6f5c95b59af86950d6c7b35e199c1ad840087ffc11020a570b9b826dd1999eead840087c243ffee4ad057085b8414ae09570aeb87f5c1a6e1737065b826dc146eb8690579827b42e9aa3f57a5685b343c6e1fd16cb482a2c1a760bf30ec582c242e120d71066b82c9486561df10b6b7d2b610ae0a694bd2ad3a4908de4adaff7bd855e29aafcd40567e2b7215ab8ad8fffaa2343efd98adf1caa3753d15b1fff0fdf858fc18fe17bf0ac7859fd059990adf8a69091d5f9a8f2ce056c5addcc9980ad8fc987ffd6c5a8f2d0fe9827fc3dee0a696d1663cb63ffee12d0eff8313c3dbe1f3f057bb5c95b45ad3e104ca831557a820cfb057d878ec1a76177b0fa3824ec11ce6d936dfa87bb43ffe9311276dbd664bfaa0bef0fcf8fd7c1316952d0f7985e2d3459952d840082d741316158b05c587bcc2be617f3295a82d2c2d9617210500835659e3208191b879c453c25bee2d69f0829a5b45a088f05afacfd413da1f5ef716c5edc2bee17776d66829d55119b62d8fff87e3c167e1f7f067f85bfc19eedacd69f0aa233b45bea2d5516668b746824e14f516c76b52459aa2d8fff82bdc2f6e15f70f7ba9b33a45b09ed6d66648b63ffed3e17e168253d739a09fefe16c20041802a02d74e682d043e9e158f0f1682bcc13da59f5069290bc49db6f59949888583ce5420c0f05f29d91c1aaa1e6504c08783c2be20d71270a8bc3c3c11a02d8fff877fc189e1f3f0fdf9785c17de0bf947e66bf3611363881718863f3670521fff366e9b12d4f9a931106b769f3611121fff56e69b64cbfaaeb41061d824ec3f3e0a3b069d82f942d8e0afb28c28355413661da505b28799411921f1f0f14835c50d99adcd8fff93b6cbfaa3f5f75a087e7c17160be50bf9968942d961e65370a6e737d39a0b3f067fa6233d39bc9cd1777bbb33939b0b5d0fc987cf412c60d630ae9859fc15e609ed2cfabefd41a4a6d9348728564bdd9ba6cd05ae87e4c2f061f83042193b6c7ebe2f0f43fa69b37b59a09ed74e461b37076acce97e7493853b59b8ccd0b1f831fc3ebe17bf0f17828dd059a15f90fbb829a5d392082d586660b374daab0cd0ba6b3ba42c5a0bbf5666ed0e4c6fab58cc666f3f65519ac469043b8215d48d20cf74d04ac335d39209f97a4a87894e2feb1d8d466c57e43d9ab8697866f232574d1b0cd840087c242f26176d46a68275c161e09df0f44876241aa6175f67ec825dc2bf21ecd4e04877d4adf26ef91d19831ac14d6166b0f3587bcc2be60bf30bf985bcc2fd61e1b0fad857ac14361d9b054582e2d55d28cb90f8a830945fe6098104b897695b2998d4d84fcac534131e087f051bbc5343eee0a690ed682bcc3c4a63e6eca6c20041aba1fa30b1885b0494caa3d8f8a6c7895ae61b14dc0a6822dd829a0bd10f66a2923829bd3e10b7b6053610021f0967ecb3935ac9a16e17f728215b9c9b08010f84826c42b628438eb26c20043c4a7ce6f326c300411121fff04a08350419c215e10ba48595c3bae1f37055b856dc3b6eac4d0bb6bb13414eacfd9062b857e43d9a7ef91d8ab9bc3d89b09ed0b1b6b13613f2904d0ba6b51343d9ac78cea26c20043e121637487a87895c1ca0d25059287b5c15aed2394424af394f6d63b1563ca95ff508b1904dc3c6824dd4f1a163751fa830b52f1a0af34d728315c3c4ae0e57114821552672517f046b65e3614d29ae5062b69e370cd2c78defd48315b0f1b1df55a1c98df56b1a1f6d32a17ae37c71a0c37054787a3c2d7e1dbf69c6c58fc13dae394f1c6ed6343d6216570b8785e3c2c9e0b4f04c7827b415e6f8e505db829a5c529b58d860082225761a868d0bd887ec412920d4905a48253c3e9e0a490ac7ac7a42f6e0a690f16827b43c4ad5394e148583da4520c0f0579a3b9485e28e8d04e89624c87798e8d85f2835542ecae355051d85d1c162e40250ae261a3616ba1f930579ab2342f061f83042185f4c3fa616b7063f827b563d21ef70534878b5d91a800d05fc87fbc3c4ad538f646c7895ae19ac8d8444b62343e921db70b1b827b547ea1e25707283494164a1ed753ca82b5bb11bc88d4c46c5bfc2f7ea88d84f6a3753911b8f0d59faa9155f7ea167f5664857dcdb260c3b0f12828ec2c2e44a5069282c942cbea7950b4f63c362edad00d0534ba033ae1b6d93049d834edaa729c290ff79ca84d005bb0d84b9834542e2a1f151d8a900a419b60adb0b6d87bcc2be60bf306a58232c14b61f4b0b8da2434129e1f4f0ac7827b5599217b70534b26d5aa72884906ac825649c2a160f0687a8454f0461e0f5486c2f95af920c0ec486e04342c6e8e0d0bb6b79a57db20a6904169d8bb021b088904f6a38343e9216b70edba8fd4a046e0e4c706ecfd517eaf494db06c7ffc13fe1dff0f9b8213c189e08af0f9f87dfda81a09730f8a8ec5419b616db0f7982fcc11960c6b0b8da303414eaac0d2123a21249c2a176d2a76b5693581bdbf50bb69091b181b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd5048087c0419ba1edd0579827b547eabd3d05e8b70f5017a0c550f12b7bb3017b4f330be283494164a159f048fb5cf4185ac969069d8245d7079d73d8f1f9f3cc3e120d150b8a8ec5415464029066d8276c146216310f798202c2c22098b0bb58292c10926e230ffa824a43e5a1608de9ec2ddd9a6a0a69708ea5e935a7b080106aeb87742eaa1f55046a8335412021f01066e87b74147e0af304f6a8fd5127a0b77649ec29a52421893d8f8482f45b87a903d05b9834542e2a1f151d8ab2eb48052deed066d82b6c2dde0a31042a831542d2a0b250f79857cc10a2091f04c58232c2b360a5b0b85825641ab20b190b74a88f43c7e66930fa8824a4a0e5a23d8efa830b4df96174379ec823e3b87b174d0b66878943c7edeed6cb4831541a4a0b25069d9dfd42b3e091f048b95255707b0d710476877c42e1259cd04c587d8c3de61e930bf599c33207b1e256f76831557fba1e3f292692ecb7fbb1df50616b25a4efea7b8b069d8249cbf55f7dd851fa1f7416ee1e255c4e8ec55f90a0cdac3eec2f443d9a1f0906ba831ac14d6166b04b59de943de615f305f98202c1616178b0ba5820ac3f360cdb048582d2c2e560a8b0bd58796c3d963b150518858c43f46a9dd0f1f8df4d9d6a7c230b088250cfc26a668d4eec77d43e121e252de58224419124fd320197877618021fff6d2eae975b5ba0b410f588295c2fee0c4f0bdba5b742b1e1ecd6b1aae5a32dbb0a757776aeb743e2ad6350666a259375bb1e254b2e76b7610020d5d0fffbb3743cd2096905b48795c3bee17cf061782cbc3e5e0aaf0ad7ae0e42c5eb86d0fdb7b37616ba1f930fffb43741a7a0b3d0be987f4c196e164f04ff87bdd31badacd0fb6831fb31bb0a757776827b5e92a9ae5066687895fef1d0dd8fffadd743bfe1737042787cfc3efe0af771f682ae524dad725053aa69b43e2ac514dbaefad741a6e178f059f85bfc19ee9b5d0bb6b6b3414ea8a9ccdaee7b951ba9eb5d8f84b0d7417121e254ebc8262c3de60cdb1d8a823b5c959c35d85ae87e4dccbac15d5cae829d5f2ba096306b182f4c2bee1ecd1719ab3257fb2177f78b485f15e971f95d8676b6b3372bb0b5d0fc9be675315ae8ad0f9e8258c1ac60bd30afbbbbb42efe0c2d4db67057610021f09057085b8570d208570f66878943fa2088b0f798336c762a965d8476bbab3ccbb176d432e826dda459865dc2ce829d5a359ba5d85e8a2973b4bb0c010444879043e920d57605662976180208890fffbc67412e61f151d8a8336c2db61ef305f98232c18d61df30b8db9e7416821eb106a482d2414ae17f706278253c3e9e0a69542e85db413dad3e174566a177bf3a158f270aa21244e8e095906ac8783ca9da0d0f0b07a845417f2a90cefcec9d1d9fca095906ac8583c2e9a0acd508a82fe491fe0b8ef3cef1e757072dfa8e3cec7ffd273a09ff0eff85cdc109e1f2f0f9f87dfc3f7ed39d0bb6be2b3a73bc0a55a0664e7614d259c37ace8575c3fae0d37065b826dc40520a3704f6a8fd411daf4acfacec2d754b3a0b3d0b27a043418fda59deccebe6750b3b09ed74567e6771c1a1dbf4c56766762e1e178f05a78263c13da08ed60287c67610021fff4f4e85a043d62178f0427afa754d3a098edf4ec29d4f02a81e8cf4eeba742feeb26cd74ec7e4c3ffec69d0be982abc13feca9d063fa9a763c5ab29ce34ec7ffde53a0d37059782cfc3efe16ff454eb2a7614eab138c54eee2b42f7df29de94eaca763c4aa49ce94ec7ffc2e9ab8695a4eb7275ae4a0a2d7b76825fbb93b1e2d0b16b327419dad1ace64ec2efd6872637d75c66d2763ffe1f2f5c1c878b42c5da49de936877dc2f9e0aaf504e6e2772fdaf7ed644e859a412ae8eece44ec7ffd413a15d70be78357c3dbe0c3f638e682763ffef71d0eff85cdc3e5e173f0f9fb5c956b5a0a750bb6ba9b3ee3b0a69438e82d543fae0c2f0edfb1c77803ab5acc38efb474136e15af04dfad6b415e6176d7fecacc7419da167ed98edb64c18760a3b0b0b912941a4a0b250b2f85a7cf6d6a5b153ca7b4761002f51d064082a05a4d9f51d840083575203a17550faa8235419aa17dd048087c0419ba1edd0579bc4742eda09ed3b177c477ec3a0a3f51faad035c23b6d93069282c944252159f048f823b4163a1df106b887eb4bace1e08fb0ec29d5c83a0acd0f1fbb784f7167e5d2cc39d4141a7616670f338245c14761e3b0afd8779c19da0b750635879ac3de617f30bc582e2c16126e230678aca143d2a0b950bfcbd8046c127a1f04c89847bc83b74150f3a831ac3cd677a50f7985fcc2f160b8b440e9b88d1d09881d8bfc9a20414de1fc37f7464077003acc396d66b007619da8fecc00ec20041aba0a7547f6879a412d20b692061b7bb31fdbceed4c567dfb6100216810f40b49b32fdb1fff0ba6ae1a5f7da082d04277efb7b7da1669477676fb6105a1fff0eff87cbc2e7e1f3f6b92ad6b414ea8235553678fb63ffeeded05f770fb63ffe0b25069287c7d10b21f9ecef6c357d5119ededdb76824541a2a0ae57136b57b36bdb0d256f76757b610020d5d0fffb559416aa17550faa85a3c145e0d3f0b9f832fc137e159f0692b7bb4147e64cd06ba859acef4a0bf305dc82a2c1461deed853a827b56819eeed8efa85b355999ceed8bb6ad6b31ddb0a2f7b0a7dbb6c6fab60cdb76f75b58dda0aaf065faf5b572d9c6ed8400835743ffee2ed0b34879a412d20b6906ab85fdc2f9e0c2f0597b11b43e5de2ed84008357502da9f6d5fb685d543eaa08d5048087c04147e64cd68f4835d418d60a6b0b359de943de615f305f985c8c3f860b0b0bc5820ac19b6090b054585eadfdd27c235574858c45b0208910f12900cb7edbf61511e8ba2b33edb0b5d0fc987ffc14eaab6d04b18358c3ba60bd30fa7826fc3bfebd6d58f4a78242efe9b6d8579827b553e9ab6d8fffbf5b416aa168f05178357c1a7e173f04f6b2eb56f5aa66cfeb6ec9b57adb1ea36b1a775b704dae26d05ae87ffdb2da0b3d0b9e85adc129e0cbf04ff88f4418fe) (ReplayFast.packedGroup 5 0xf4956ab27e00fbffae80351be857e419ede80385ae87e4d7ffa096306b182f4c17fe15f70afcbd255944a9c390ba6b05b37ffb09f94dde77ff63ffe1eff057b857e52ff9cffd8fffbe7f5cffa1eff04fca5ff787dae1dcf3feeaff4130609f970ee8d6ec1a4a0b25062fa7394193dabfdd9febcff43b7e85fcf9fef4ff5ebf9b3fd861fa17f3a7fb0b5d0fc9829d547ea6d93061d828ec2c2e85fd04b18358c17fefe2904fcb8773ebfbe5fd043f859fc13f2bcbcf2fef17f413f2e57ce2fec27e5d57985fd84fca79f3f3fb0cff04fca8df3b3fb09f95b7e667f613f20d5d0bc987ffd6dfac1fd50fe8260c156e1e4f757e687f703fae1dce0fec33fd46f981fd8fffb7bf55dfa0c4eef7ec7ffd9dfa09ff577ec2bcdadf9cefd8fffb5bf415e69cfcdb7ec5abdec29d6fdc47e85d35cefa0d5d0bc987ffde1faa37d497e82addd5fb1ddf055f82ffc3eba0add0529a8ef43dfd92fd8600b87741346bcfd06a0876dd26f9bcfd8fffab3f539fb1dff0f9fa6df359fb0b5d0fc9ac5f43e7a096306b182f4c894a1617051d830ed91fa167f7dfa9b64c2bee16cd60b6723f6159a8968c47eec3f5e1fb098353be6c3f616baa37d4bbe87cf43b6e1f4f05ff91295c3ba1617051d830edbafa15f76bbe829d4db26a3f4ebbec320c2cfd977de3beb9df63c9ea77dc2f4b87738efb1fff45be87bfc3e7ee1dd4dbec320c3ffe1fbf0f12ad03316fb0c0158be83505cc9a937d86418789592f9a37d8fff82cdc3f1e1f7f0b7fac5f3bafb1fff7abe830dc3d1e1f3f0edfb51f3eafbd57d05ffa6b93aafb857d755eb95f61aba1f5d056eb46f30afb1fff78be8789592fa9bbd0f7fad0343f7dc97d855bad0342c6df17d8f27a6b9362fb9e7d069b85e3c165e0d3f059f823fc15fee1dd0641a2a733cfb080106aea29f43cd2096905b48795c3bee0c2f0657826bd7072162f0f12b7bb56bda0b250ae787b3cae860a58c53ec35742f26d47d0eee8318c14c6166305a987adc1a9e083f0adfbba1414ea0af304f6a8fd511cac93d5a9a751f610021f094dde82a0415c216e10aeb87f5c116ee1dd0641828ddef7a0af304f6a8fd46b760d1b0f798222c13160831042b829a56a220d25059285b5c19ae08ed74747def62e9a09a30579827b5b0ea35bb068d87bcc1116c93d0fe8ad4d3377b0d5d0bc9b06f42bba0a4f0eef82afc3eba0add0529a8ef7a37a087f0579827b547eae5bd0f12b24f42dee17cd457287d8c11da3f5f665cb3493cb7b174d0f1282bcc13daa3f5649e85bdc2d9ac2e50abfb25a41a7608e766b4a4893a37be1bd05e8afea3c37b16f70f66adda3837baebd0b878357c16bee1dd0641a77b43ebdaebdd55e829d5b57aeabd0400835742eaa1f55048087c0419ba1edd0641bdf73b57b08010f40baaf61906e1dcd55ec20043e12bcbd0f40826c42b62e1dd1add8346c3de6098b047687823797b9cbd05aab4e33397bad3d0681a52f4147ea6d50bb68d6ec3c4a2eeeca5eea23410020d5d0baa87d5411aa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9d70eeb87c3c3f9e1e5f04af82b7c2dbe09df0aef85f7c3fbe89830baf827e55dd21e25589c825dc3d9a1f6d7aa46260e14ea09f904f682bcd47ea1e256b418315477020afb0f7d834ec117640e5064b82f8dd94a1e9f0476b3a13ad07e6834908825dbcd07b2391add8346c11361ef304058222c13161dab0ff9ba8e39507ab030bb6b4a0c12aed302e941c7ffdb90608370f9b82adc2b6e09ed62fe858dbb9071fff624185a3c189e1e4f0ba7827b42b1e0c8370eeb3f642bf217b6e241fe7f43ffee8830f9f85afc3b7e8502f441c7ffd8e06b0830431a140c2bfdb0838fffa020c3dfe17370b9f827e54ef98083d681b140d67fa970362fe835742f260bff0fae82b7414a609f951de65c0e13f2b17d04f6859fb8e071fff04c1832fc2ffe09ff62fe827b418fdab03fa81acc0c197e17ff58816cc0fc606d3038517876bdb3f9e303c18185a3c2e9eb102c181c7ffd3a0615ff0b9fac40b3a07cd030adbbe40b5a0709bf42817340f0a0608637c817d40e3ffe0ce1052b8255c2e6e0cb76281c26dd0a0709f958be7e40e3ffeb103041b85a3c145e0d3f0b9f832fc137ebffcd881e67f42f8a0a556cfeac80c3c9e1f0904fcb87742e0635bb068d82c6c2e36089b069282c943de615f305f98202c1a1e1e0f04c58232c3b560cab042585b6c3fe6db991d8aa415364070889560187d24156e16b77326827e41a4a0b250f6b82b5d39ca35bad601c7e4c3ffecffd7c018260c2fa61fd304ff87bdc2bf2) (ReplayFast.packedGroup 1 0xfffbee0c2cd20d570bfb82f3c3e5e0aaf0ad7a140bf7071f090fffb4e0c3d6217890b2b82fdc109e164f05a7a140ba7071f090bc987ffd950617250f9282294194a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124)) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 25, 32, 41, 65, 85, 87, 90, 113, 120, 152, 168, 193, 207, 212, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 212 ||| 2 ^ 249).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h25, h32, h41, h65, h85, h87, h90, h113, h120, h152, h168, h193, h207, h212, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b12 b16 b20 b32 b42 b43 b45 b56 b60 b76 b84 b96 b103 b106 b124


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1060e06830301036080c000d0ffac1fe80fea1bf40bf580fd077d41beb817d027d403e83deb0efe077a86bd60af41cf5067a813d023d401ebc3ee81eea1b740b7580dd075d41aeb02ba04ba805d43ce81cea0675c34e804ea0874007581ed06ed4176b01da0eda836d40b68136a01b5f0f5a075a81ad06ad602b41cb5065ac0968116a02fd039a0d9a87ff7047e0fbe874d034d60534077d009ac3c6836fa0e35031a011a870d7810d000d41fa80fab0dea05ea80f5605d409d5076a81b506b5415ab80b50335411a801ab07aa03aa86d560b540355073e87550355402abf0f2a072a8195069560a5402550e2ac18a808aa0854005587e503e540f2b82e500e543b281b2b0f4a074a86a560a9402950e4a832502254012bc1e280e2a1b140b1580c5074541a2b028a048a804543c281c2a0a15c0428382a0c1404158205000543fcb07f203f286f9417c807ca1de5f06f202f28279007961ee40ee50372c35c805ca1ce506720272823970fb207b286d902d960d6401650f32c0cc834ca0265063202328019783e901e943748174b01d206d28169601a41ea5035286a902a94054b8729032940948114b01920e9283496092401250712818900894384bf8109020943f881f8b03e20de282f1603c41dc502e20762c3988198a04c5c01883e8a0f44074586d102d140a8b04a200a2879140c88348a0a45e02441c4506220222c10881e7a0f8586e102e14070a1d84058504c2e018406850d420542c3908190a0485802107c14160a03040d050282f8241024f40c08140b01020e028301604040805000280fe077e41bf3817e027e403f00df3057c027c820f600f81f7903bc86de02de406f3c3af03fba0fdc1bdd815e025e402f3073c033c829e404f018f20eddc00f03f720fb807b986ee02ee40773036e0d6e876e41b700b7201b9f87ae03ae40d70357307fe03fe82ae604dc02b90e5c832e012e41ebb81d7022e401703e73079c039c86ce60b3803390e9c834e014e41273c02703c720e380639868e028e404730e1c061c86ff4107000720fd9c0fb017b21dd80dd9817600d7413b300ec0f6c83b6405b039b204d9f046c006c87d603d660b580d5904acc02b03cb20e59032c0d2c80967022c002c871707e660f9807990dccc07301b320999062e00cc87a67821700a6419300933038c0d8c82c6603181d190fce81e700e740a338246004643c301c33030c050c808661c180c19020c8206000643fd3fc1fd037d20be803e9877a037a40bd304f400f483ba0067606e80ae90174e1ce80ce902740474c01d03ed20f6981da06da406d20d68069d0f34f03340534809a031a6046808690034c3f501f521ba901d40ed4816a700d40354872a032a6011c061d0454c01503e520f2903940d9480ca7c3a501a5205280929804a078a41c530e140fe483f240f9037921dc9c1b900b9209c80ec982b20732417fb046407a486924149038920c49e044808490fc407c4c37101712038981fb036240b1209880bed00c4e1e880689054404f6c09101112008983c201c243dda1b080b090d76fc1a10121201081e09838201824141301040e048202400103fe20ff1c0fe037e203f01df1817c027c403e30f78077881bc435e015e202f1e00f01f7103b80db8c16e006e21d71835c015c412e201701e710738e1a700a7101380e38c08e010e2007187ec01db407620b6c036d0eb6f87ac03ac4356005630e580658815b604b008b1005887cc03cc40e6386cc02cc41a6002db02980f36824c601301e310718828c008c43863c0860106200301fd183f406f4417a301e80536877441ba00ba201d1c1da035a20c6c0ad1811b07eb41ea304d600d687ab40ea016a20351fc3aa01aa2055009518054079441ca303280d288294009461c5008510fc8e0f9008ad079601c8c3b20165a0991804b03a440d221a900a910e48f064802488024028b60f101b110588c06203a220d1102880488804470f080708818403046041008110008c3fc01fc207e10df005f080f87c3bc00bc209e001e187b803b840dc30470007087d840ec00b9a01cdc3d9816c203601d6183580158412c305660166873341998099a08cde01601e6103300d30c18c008c2086183d3001843f420fa00b4d0dd0e0ba0034d0ea601d0c1a980a9a094d816803a8435420aa0014d0f26fc05401c9a1ca00ca180ff01c8436430d260e90834840a4012420121c3c401c420a2002218708030840843062602268213400983f1a0021e0f8c1fc107e003e0c3780178203c186e302e34071a1d8c0d8d02c6e098c09c100e00f60c1d800d821ac186a307234111a008c1f0d0786f81c3003043e801e8303a00da080d061d40054104a08050079041c83819006904148004830e20062081106084000410fc083e006e040703c3b001b020580018187a002434021b0f06074081a04350015020281c19003e020f000b0180c0014043c030700030080804080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf905cb44d961ff2040504e74559615960ecb071982ccc15160fab0c6283f6238cb14790519451961fb219a90fd2441960a121fa585a582b2c140a098489d2c10041f120de105f08149c134e0ff9075382e640aca0fd909808632415151f2584f986fc437891b25855082a02264b0ba30d84474961e3a0dad028e838742e72162586de82ef408b91225871181172384b040b0505838cc09660a8b079987b12378b09f307f9838cc15660a3306c587b161fb216c5820082c7408b213610a62c6e64173918c5858e812f433f11f4584d9839aa2e8b0b6305d5811ac1c6604b305758286c3482109909884691616320a808922c397417391c45872a82bec13f60f1b04cd844e41eb6047089c2c26d415011d8584f986fc43e091985852e8377417391e8584de857842fc20f430ff485682290b1109090287c12210b0dcd07ef47c16163a0abd079e82e72260b0f910764474160ae604f30719826cc1fd60deb08fc468161c66040a8902c2eac08d60e6b0719812cc13660573050583acc2b411df984c586bc41e6119f9875e82e7223f31d79056147be61ec61591028e83a6c130e1e91078d8288c1b8e0a128bbcc3f1c14260b870a4c475e616c60ad30bd0465e61fd60a1b0719812cc15161889058c810e228f30e3304f98362220f30dad09dc47ee61f9209d107d846ee61322048c89dcc76041dea0e9b0703466e615f609fb06fd83c6c13360b9b04ed83d6c088e1680885cc27f415851f398eb8838722e730f6302b18398c09260e530509464e622b20a40889cc280408920b1b04ed848e61482049107e4450e60a460bfd06c9440e614020f630576828741ed20b0d0736812ec1426099b074383934089a0a5305b08391231b3044905ed83cec29620fc88dacc3d8c17520a1d023284cc232b30b6d05094456608920b1b054d83c6c1d360e5b0e80451661cda0a128c2cc2c7416c6047d053e82d0a373311a9054044e6635620ac28eccc290416360f1b07cd82b823d33099b07c345a660ada10f08d4cc3a4414811299828e858441425149982768387231330f1b06e3442661dfa0ee28f8cc710414951719829082a023633106905c444c6609661d1984c5810e22a330ec9027282c52223304010bf082a022c330b1b054d83c6c1d36098707e38450220330a39098047fa629120dea8bf4c3ffc085a0fcd071f477a6099a0f7d0cf4c13d425620ac28f74c2d8c09061ba1088883b8a39d30e330575453a608020ac107a082e242de20f308db4c28042b220e9b054d829041d220471072d83d6c1e36099b06e383e1c2321106987f982acc1b1604388dd4c3ec408e20dd10a64456a61da20a408cd4c38cc151511a9874c810e23d530401055c81504171112a98719827ca39530401079082a841f7110a985008112428520f1b072d811c41f620e9106e883b441f920a4105ed83a6c153514298be4811223053052b04d982e2c087117c984ed814ec1f920aed06e883da233930a8105f883b223d930a81020483dc41d9112c98771826cc1c3514c984c883f2231930e330725443261e720a388fa4c2fcc09660dca8da4c3c74382209830f78455261e3a0e5509248360c0a9a053d07bc4492614020f1d07b18117423120a13098483e940a6a05390520839841cf11189850082e0c0a9a0f5302b082ab41ce9148984d9813ca3113040107998262c26c20a808d84c3d641c89130987b1839b41d260e8c8c84c2eac17391109889085a842b421a0982b9813cc1c6609b305d583fac1bd61f608bf8c2e7437e30e3305d544fc608020f3305f982a041c1209888f78c38f41ea516f185f986bc609660b728978c3d8c088612108a78c3ff41b2518f184c583f6221e30f5b09e88266c1cda137187c3814723ae3051d073684cc232e30f6304ed810ec1e360b9b057d8261c084e0e55028e838741cda12508dd8c112416d21c51072a839b41bf6051d05cd8111a35630f750958c27ac09660a2a8a58c2bb41ed118b185ce83df415851f3184c5812cc13d51b318c2083f22266304ed0509474c608920f6305ed83bec170e0fc70ac883f241c3a0b690776839543fa30993050945f461d360efb072a44f4608920f63072d83d6c1e36099b04ed8371c1f0e0fc9050983bb41c3910d187ba83f640a5609b305c544d4614020f1d056a8275408be056d028e864440919125185a98284a38a3044907b183bb416d20a13072a8371c1e360afa8ec8c3bb41425159185c383f1c23231601028e47a461e3a0e4707638117414c6043d02b14624612f20bbb0f88c3c6c08f51711879082cc236230bd5070644c4616c61a410bd082b0a32231d6107834444608d604b3050d458461b8e0f1b04c3448461e2604028e08c13b41306054c8c08c384c14251011871987f8615160fd88bf0c2c7416c60a330b7085a822bc30b1d05b18102c224216e18719811f414fa1f008e70c3c7416ba0add02b14438615ca04788fb0c690432c117618200868041f11136187cc83f623ac3049b06c34558616360a408cb0c2c7416c61c61053e86e843c820ee28e30c2c7416c60f430261811f42f430ed3077146e86163a0b63053e847022b4304010e9082a0408a20b308b50c2c7416c60a33079983acc1c6604b304d982bac14360e6b0de0474861f1219410aa083b2222430b1d05b18102c14160e0b0719812cc13660aeb02358386c37831a41077183b4c3c8204c308e0c2c0c17391ec187c483ffc153e0ec88960c2bb41f911cc1879882d04087118c1870e814743e830aed02b683f2236830449027482ba41f911541872882cc232830fe10798445062c020e1c8f20c3b4c16fa0ac28d20c2b4c090604c28e20c2ccc1dd51441851c811e230830f1b04ed44106173a0a810735826cc1d65138187be810323b030fc70b008660616b60bdb05c385a0608e20fb10224838740a3a056904d483f223e030aeb07a145c06094a0b45058a44c0615f20fb88e80c2f6c1f62190186e883f2222030fc90268829022c03180107b14680615020ec90799812cc1415180186e983f4c1425) (ReplayFast.packedGroup 6 0x447050982db40a39128b850083c741ec61f3d09ee87bcc14260b6d023281474130e0d8707c383c6c0936099b071d8289c1eb60ba90fe183ec422721ef9022e8118415b20e0505d1829123de70f630cdc84f7414260b6d0232814741caa09870aae83c6c09f60fe48eb9c62b41ec5157387c48631417560fab0235829ac1c660b33025982acc13e609cb07658282c1e960b15076483fc409121ab307918594a35670b05050244ace08160a0b0a59c38cc09660a8b0799811ac3c651b33822482f6c1cf60fc906f28274416f11e33858e83f64237a1233820083f6423521be28c19c102c2ea60e3307be852b237a70ec90ca082a023ba704fd056183c642bd911d384c58528a3da7042d0a8e45b4e09e6145504d98380c1bd604c28c69c10041fb2154d05ac45d4e163a040b0505838cc09660aeb0235851f23ca70ee5072a4594e1eca0b848d29c3c6c158d125385448614c0a2a14928c29c27cc17e60ff30719812cc15660bab04f5838ac3185119382248604c1ec51693823a829023527106302b144a4e08ba0e3505204524e3af20feb095485fb23e270e9b0b89c391c1d8e11628989c11241ec60a47072383c6c1d36098705ed83f1c2b220e1d0c09c15b41cda1d9107e445f8e20c609f48df1c2964150113e38500844542bc70f6102708290223c70401058e814241b1209f307f9838cc15660a3305d58362c1fb20a59072c853122ac70a810cb1c156417391163878e8418c3506056304fa837d41c7a09dd022e4418e2c4a0f1c8fd1c3c741ec60ba304d18768e08ba042305094668e1f120a1f05db8399c1d911aa3820083f6414b21b148a51c2c7428460fd902ac810e415320b9c8991c277409ba05628a91c448c1b8d1923826e83cd222470bcd078d849722c470b63077187ba438d91c238b6a82c722847040105408126408711fc38211873841b251bc38e218296437291dc3821682d5a2b870401058e82a64093210408b61c2d8c1e6615fd025983c0c220518c38e0182b0a21870f6304ed810ec1e360b9b04c38109c1c3a051d027687f422c871f3107ec4690e16da0bcd0ac84710e08020fd9026283cc417b20b3105a087a341c2209988ac1c100409ea0ec1021c47a0e30220ee28b41c14b43b011a83876385c0c1b7a0e628a41c294408a20e828841c14b41d3619808b81c3c741c8e0ec7022e8398c1eba0a628881c286c1dc51e03820084b341e820f308901c6e740a391c038dbe8130a28070a330799838cc09660aeb0cda82b0a27fb042d0dce838722bfb0a330799838cc09660aeb050d85df225fb0fcb0515838cc09660feb04f585df63af204c28dbec2c7409ea198507ba455f6173a0e030771445f61c6604b305d583fac13d6107d0261451f6173a0e030261441f6163a0b6307818140c1dc61e4105ce456f61fb2179d08dec396417391ebd878e83d8c13860dc30531472f61ec60aa3052983b641ef11f3d8224812a421391b3d850083ec4371a15a88a9ec51641439193d87b183d6c27a2099b04c984dc2247b0b1b04ed84402287b17ad072a8711413f60ad104cd8667227bb0dc7021383c6c17360e5b04c3810ec2d011add8719812cc175609eb05618130c1efa16748baec10041f120de105f0829e22abb098707c383c6c133609db07ad878b224bb0987028e4717609da0b8307264617616b61b2d04c8811c22f3b0a99021c46e761f0e119d04cd83b44333b0f5b07d844676130e0f87078d8266c1eb60fb10238837442271109d875487f3408e1171d850083a44132219388e8ec49141685151d82248371c1f8e0427078d83a6c17360e5b054d810ec1f621bcd0c8045fb608020f890738815c41d1115ed898c827aa33db0d8d0741447b61ec60dc70713856b235db0e33059987db409960f250278812123edb0f89020582b2c39ea0ec88eb6c112432e20fc906f286ec43c99166d85b18392c1fd6182c8e36c3fac39d204c28c36c2b0c3e3204b88fd6c3b44353117ad86f2827441caa1c4d07d8456b61ea60a128cd6c276c08760f1b05cd8261c084e1cad8f9c83d8a295b0aeb0561462b61f8e19590ac847cb61b520e548b96c3a6c17b51b2d822482d6c17b61fb88a96c28041cc2046107bc478b61402044907d8811c415a209d1091c460b61dc60483087047f361eb61e99028e46f361402042d07d8811c41da20491052047b3616c60b150ac6811e2259b04010575827ac1bd60e330259826cc14660a2b0279865322a9b0b210598465361502114d8b8883dd23c9b0e1d072a8111c17360dfa8e26c27ec13360f5a8c26c3e240816138d072883b22371b0a91023844e361f160e4b080c45636090609a50771446363e8a18c48f46c10041f120a33020587236260a0a808a46c14c4311b057305b9813cc1c6604b304d982eac1fd6098b06f5875e42c1b0b1d0c62810e43a0a04c30c06c3f641cba1ff585ee82e722feb0f65077146fd6140e0e07028383c6c1d36099b05238371c170e09c70e92473d61fe20b6504c2463d608160a0b0719812cc1516046b0c62810e22aeb0efd025c465d620220a3288bac3d4414520e308b3ac140c17391a758832838cc15160fd90521863141f56046b0599812cc0a96044b0a20466d614361d7888dac15cc1ee60e33055983fac17961d79058a462d6326a0f88885ac3e241f66057304e5838c4162a0b290788464d616520a29058a87d2409111a35858e828cc1e660eb30719812cc13660a8b05758286c1cd604390ebc82e741cba0ac28b6ac28cc1e660eb30719812cc13660aeb050d839ac3af218b089aac2bec1df60dfb078d83a6c17360a4706e383b1c088e1d248a2ac2c740ae61d05071983df432111b95820082c7416c60d9d023e829f41e860aeb04f5837ac1c6604b304d9828cc131604f30d8ac730415011315853e83d0a3a2b0b190208877e408711115878e8366c3dca0b9b05de836f40a8e045c8c0ac3e241fb21465054583fc41c66040b076445796173215650284826123dcb0b1b054d858641e360e9b056383f1c2e7215908fb2c4d941b2e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b0213858026803056505cc87b34309928018575827ac1c6604b30bffc2eac13161ec489ffc11241ec60bdb05c386d04175a0fad020e46bfe1f1a0b91021083bd229ff1a3b07ff862ac20b60bab07d5811ac09860e330599812cc150609ab06d582cac1eda0a6d05fa877aa20ff1bc30c6947efe2fbe1313083146efe3412152e89dfc5d1432f21d790ee9862aa237f0fb10530829022d7f0bab07f5841f2257f0b41059082a02297f040b05058382c1c6604b304d982a2c15d6046b070d878fa227f047d098a478fe3af204c3056182c74301a18f48a1fc2e1c1f8e16010e5647f7e1f8e1ade8befc5d3c251e160106e383f1c1e360e9b05038391c361d1adf8b0086fda25bf1f41070e4737e090e0a87078d8126c130e0bc70e5646d7e34120b3107c48550408a2102f0c6285784385d1a5f878e8391c1d8e1a83083182e8c244a05628bcfc1004163a1f6f0c46854bc1e620b310ef78154414a2102f0c628647c0a06107d05ce868d413d60a8102598262c2351191f82008130c2bfa09eb0540812cc16821d188a0fc11ec14f60f1b024d8261c1bb60bc70a2d477be1fd6041b050d838cc166604b3028582a2c09160f330235863142ced1f6f8a37875e41fd60a1b070d838cc096609b302b983ccc1c160f310b9782cc228df103b079882cc4275e18c50ee98766a275f046b0735812cc13660a0b075985cba2d5f0feb050d838cc09660a8b0799811ac318a14a28b97c10041f120e110208872322a5f0b3107c48550408a2102f0c6287094385f11190ca083b22305f18f50764440be08020f890235839ac096609b3050583acc37a511cf85d5811ac1cd60e330259826cc13e60a0b07598741a3e9f0e070b8945d3e145a13130dfb84a3c1d360e070d874453e1ec60bd304e98284a349f0e8d0c2782c1c313216008c27c147432220e8c8fc7c1004318a103b05d5839ac16620e3304d9827cc1d661719024444a3e15361619074d82f6c1f8e11930ac845c3e20c61b0f850083c741bea09f5021a828d42d26045c8b07c112415361619074d82bb417b61af70d2183f222fef0509024446fde17b60b8707e38616c2b2119f78b0887e8a23ef042d090147bde37ea1b768b7bc578c14011af78bbc83d8a25ef1d730e98473de08020f89059883cc4142205110e4646dde2e260e9b0ebbc2f6c210d1577821c842dc2d8a1bb70fb2459de376e04388d3bc3b143c660da68e3bc3f64356e04388c3bc7af41fae1083076345ede0a5a1c3a8ddbc1004163a0f310d518528c31a60b41024e82662356f040106c482e24094204c10540442de163a09fd078c87fd41e8513378247837bc34ad1537820082c7435ae0b5507aa813541bde04f507e5838cc1d560feb0ebc827e416c61399097e82bf41dc60f9305c982cb235af0f8f0d2b44b5e1f520f508e6bc27141d8a0e0f0587827e417b20a8b0d7683a2a3aaf0b1b054d83c6c1d36098705ed84caa34af09f9053b8100426ce11870f438665c3ef6127b027a83dd41faa13848ccbc10041f120b1d05b183f14084a0ae30af3813d41eea0fd50bf3838cc15d60ac3026186df41bba0fab073582ccc1366054b027583acc1d061ca9054045f9e08020b1d051982eac280d15e7858e83f2c1456052b0719812cc13660bab04f582e2c173a04c305ee82b141fb11367820082c7415a605150b9384eac173a16a707e5838ac0a560e330559826cc14660ff305c583f6408720559054081304171116a7820082c7409ea0f7507ea836d41fba1975054045c9e08020b1d024e83df417aa1e47027a83f2c08560a2b0295838cc166604b304d9828cc1e160eab05d583dac17d604730255827ac17160f4307ec848cc087211a90b628128c16b20f190ffd83a0c09420aa104c683cb23c8f0401027a83f2c14560e330259828cc1ed60b7304f583cc416620f4305088520c1501118785ea877a23d0f0b1d0d7d83f2c35ba0a2a8e43c37e424a5148785638298a310f1899072d4421e170e132a8f83c11241ec60a250712839523a0f0d8905c4810041f1204f1057886722340f040107c4838243d91140785ce836d415011007879082a023ff70f8907be84e0436220f290588457ee29760b308cfdc694c1af511fb8b6182df4280516fb8f6d86dea35f70401058e813d41eea0bd507ea87aea3ef71403057e855ea36f70b1d0dad84eac1739157b85b183ccc384615fd02598380c2205127b858e82d8c1f960a2b097e838cc09660bab07f5827ac15860f7d057e855f23d770eb5055a8410235770d91089d44aee15fa16d30771452ee0ae60b730279874141c6604b304d982eac14560deb0e01444ee17a20bb08f1dc38cc1fd61d788d1dc13f41e32186c8e1dc4f8c37ea1f130cc0440ee0ae60b730279838cc096609b305d58262c1bd6160c8f6dc2c7431b60ac30cf4827ac0aba13188c6dc2c7414ba0e5d0c14813d236b70b1d0cad8377417ba10d08cadc2c74098612fd04f583dd409660fdd0c784516e0a3a185b88c98387220b70b1d05758686c2fe11b9b8762827141b5d1d9b858e82e7434360ac3026183bf435370f89058e82d8c173a0e0305ee83f641516098b0719812cc1fd60dcb077182f141f8a0b148d0dc100415d609eb0719812cc1466098b07ec810e40ab21a448ef5c1004163a0bab07d5839ac1c660b3304d982a2c1e56056b057582aac09d60eb307ec810e4158604c305ee871ac15020b190fd5837f238d70401059082a841f3219ec8fd5c10041d820b41050644eae08020bab0735838cc13660a8b07e583acc1fb21cab87ba8560c364918ab858e86e84173a04c3022c8590a265704490216854ae1c3a04ed0576875cc1f91162b87318158c1e3a0f6307518368c3b45102b822e82a8c142517cb85d58474a37970f8905d5811ac1c6604b304e58282c2a3116cb82ab814b41f3d12cb8eb983a6c1536097b05bd8381c1c8e0ec70ca584a2c2e260b568ca5c28041e3a0ad5076a8155c20f20f9e8e25c6e2c1caa044907b1811941b5212988dc5c3d8c15f60dfb078d82e6c1b8e) (ReplayFast.packedGroup 6 0x1d79138c4a266287e0e9b022d82b84763204709b8cc27e45291271991448c1c276330e5b07ad83c6c13360dc707c3872b26a3309f90500811241ec630e905d683eb408da097707278127c16be0d7f04f18378c08660a1d04c38361c1f0e0f1b024d8266c1636048707a383c1c168e0f5b17748fda443d204af05e88113417620fa10d4c487a66b521d791e444bba61e3a044307fc8101459d2048d054683b7408052ce985008110c1d220ab11b088290261d30b1f02198b6a27ed3098707c383c6c13360b1b07ad8aea266d30dc7021383c6c17360e5b021d89d2272d30a01022483d8c14260dc705e38109c1e36049b05cd828ec1676043b10348e4241da20da11e9883da4299120698500811241d220dc11e9882ea432012ba992a48280267530ff305c5871da7b530a9519144b6a614ee36a89ad4c3fac14360e33025982a2c1f96046b1e08862226d530f1f10e48a524672225291e1448aa614020f6304d883ac44652184f0736815b423260a130a1486d241b42170307518268c1e112329850083c741f821323059a494a6451233089c94c280408920db106e883b441f920a4102b682ea414421a4e9914c738425e21e909e14c3efc14023dc907678260417021fdf19008ad841d360f87022d8266c1eb60ae113a448f26174a0eb89ee4ced2414fe2b611ba48f2241e5d29c9823885a645a8121c9850083c741daa09d504ef82f7c5292311102248c80439be0fc906e882bb4089928c984c383e1c1e36099b07ad8ba226e930bd112c449d26375204489da4c112423ee2d0109fe815b41cb60aed0d98495261f621fad02384a526163e314987c788526177e0f671f444b9261402044904c383e1c1e36099b04ed8121c1eb60bb107488264472120fc907d08368415da054d0a148280c1cca09e50bae8269c1c960b990808496261f0e2a4104cd83a441eb60bb09f44c11fc59112e8987d8811c41d2209910500848f40891228987208844279132f4118384b22614ee0a5f1c44492261dca04449c44c3c7c137e0fbf1b988cc244e112f09875d811ec52012709872f839dc14fe2d089984c3fe41e5e22b118384b426089e31091a70810fa72131d9905004a42623c60f6e9884c8ac45c120ec51dc84b826089211e302778c1c41e5e0bd107728fdc45a021b9d0f6986174287a0e5b02ad83d6c1d360f1b024d8266c1536040707238276c1d76047b02438389c1c760f0704fd8b3c41d2232f1085483f241cd215489978c11240ada0aa90dac4b3c608020a0105208388443420a8106f8871927ee33b7107488a9047ac234609db8c28041ec60bb1072d8156c1eb60f1b024d8266c163609db06e383c1c13f60f87072a891c41f821309050982e0c134604ed08f6491c614020a4106d08868260e30f89058e862243e4a04b305058372c13d60d8905c481024340e0ec9051983acc1c520e3304d982c5415160e6b07ec810e408b20bb90e8e48ac63af20feb050d8386c1c6604b304d9827cc1e6613f107058e4026e630e411088810fa766304e70227894c266630e790f888cf427a6304550b008621c1761253187df828041e3a3ed1076a827541b6e041f05ef810cc1b5a2f41071783fe458630bd108f182dbc1d8a0ee502248cf441e3609db024387174089a1c4b09604cf4608920e5b057d8261c17620e55028e83874135210c309604fb4608922b5104e48103c08ee043319a88bd040a6e3c91071b8c3441d8a11e3025b4c34626aa11e3025b83b941caa0da5117082cda56a3255119a8c3fe4080a2f4104e78f244165d25518219836b41ec632511b2883f8c462218769b28c28041e3e31909d28c2fcc13161c769928c5bdc16360a9b078d83a6c15f60987056382f6c5722132b0f838271445c20bae9dc8c478c09dd2b91918887af267231d7907f58286c1c6604b304f982a2c1e661c7698c8c76041d360a9b07fd8381c14820f1d07da84ee4324609f49e48c27f416320439054583a2c1b160e33059982acc1f160a4b07f9838e43d512b1186d685f8a66230a7f168848c46138a22e102b74b446251e1313022785bdc20c617de9888c264426a1211182ba8a8441ff23f409b08c3934089a0a7507c14a84608660fbf02738ff8278230401058e846a408720fd905ce83b041fba0b749ff0c39dc1402044907b18cb84175a0fad02368393c16be0a1d04c383e1c1e36099b058d8121c1eb60a41076883ec41f42044c9970c3c7c59c122e185788126436312ce19c708d386097e24e18266854da71c30e5f0227829fc7e820bd11f108a9047ac2346115b0c11240a3a19ad096f4f58608920f63058d82a6c1e360e9b072d82f6c13760fc705d886aec1322053907e486ccc15da0b830a9e4d18614020a4105d08368423c604ef076283b94434209db06ed83f6c1e36049b04cd8396c14f60dbb05d8839e41b22053890d0c11245e420a1d057683f2413220bb1072d8156c1e36049b075d8291c1b8e04db071d82fec144e31c09790c11240ada0ded07e4850a431b20f69078d83a6c16760e5b05bd8126c17620bc7081c4f8861402044907b18b404373a1ed30c2e8396c0ab60e9b078d8126c15360adb07fd8391c13b60ebb023d838ec144e0a4118e0815b41cda0fc9050982f941706152d0a144c70608920f1d07b18287415da04ed07e48284c13221b590232827c4144614390a7881174166a053915c04fd061e5e2f41820083e243e4a0d8905c48102409820f710c174b5060892051d0db48261c1f0e0f1b04cd8276c1eb60fb102388134429912a4185008261c68820f1b06d0855826883044904c383e1c1e36099b04ed83d6c1762099107e48379428512b81826c826440ada0bb1072d8156c1eb60f1b024d8266c08f60f0707c3835e437720b8d050e4aa0608020f89025082fc41fb20ec90d0282a2a71030401058e827cc1fe60e330559828cc17560d8b0540810e41fb20f190cb14b40608e20fb1076885c7272031a0706c44a4060a720e789880c362c29452101858e828cc1d660e3304d982a2c1cd615bc9900c10ec335a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0b04f582e2c1586204d024e8397417b20b2105ac48136163a1ff50e214be3609ea24f507ba49e3616c6188d0ddf83b8c3ede1dee9ec6c10041f120e491bda8287c1fea13ab1586882341c660a33187a8c43413160b8b0259826cc16e6052b079883d0409e9288d84e58d5e41b95208d87d9815cc15160fcb07988560c1e212b0d8e8a8c43414660e33054583f2c08720f75078c88ed2621b0401187a82a0413160b8b0259826cc16e6052b08a648836163a0b63023e829f409ee09d707a1827ac1bd604b304d9828ac09e61e03027a4afd6221216fb0c4687dbc3bde1d789afac2e641fb20a8b04c5838cc09660f8b07258372c147234009d7ac3fac29660a1a997ac2d8c164a0519058a855d42fe924f5820083cc47e6a0b30987ac100408720fd915ba82dcc09660a2b0e554add608020f31095f82cc27aeb0a330759838cc13660fcb0575839ac3185217585e6842127ceb0b630fbd891d41c6605730575873dc15860e0b0c1982bf425912475820583fac55c9287585e68373416ae24e107ab4bed62d7e04c29bdac287c266e051e9ddac2c7c6d692bb5872383b1c352523b5858e82e742fce0fdd0808496d61f960e2b0295838cc156609b305198cea26d6b0a771d5a49ad61d9a1c869d5ac2b1461692ab5877d82e1c2b220e1d022483d8c25ee1d3105a987cb2616b047f05df888d27e6b0f4108034bcd614020449078e83d8c14820fb504d082bd4086a045d051e82a8c0a9a0a4d05098464c15da050d05498288c1f9209f105d4488d613f230349e1ac3e241d920fe10ca0838c41e9a0f50981acdf5409ad2035822482f6c170e152a9beaca1e467223ed50ddf87dbc79ca14bf081d85e7c1c661def05198ab947fca3ad49f6ac3d34159a3fe51e448eb5608020f89058e82d8c4b2a09f306f982fcc1fe60e330599812cc15660a33053983c2c17560f6b023982c2c16d60b7306e58362c3c66043907ec89a5450aa0e0105a0846a416320b59071882f741ea20b430534837f40a260b14942ac1004163a0b631c4082a04133205590590839741c620b43078883a0c08a618b492cac86541e6604b305058b252432b1c770545838cc08162c94934ac10041f1204a1054082d0425ae0e30964ac10041f120b8906c48b8541c660a330e3b83a2c13160b33025983bcc16e63915076483bc41f52054107184e45608020f89051483dc42e320e30970ac10041f120573057982a2c38ee043907ec814cc098204a1059983bc41ce60a4908ba4ff9608020f8908e78d5947dca0b8906c4813c415e22a81054085d8414660fa90234838cc21693ee584f983fcc1c660ab305198c40255cb0b630e7b84aec3a093ce5820083e240ae609f3079882cc417120d890514815040a420fa90bb04ed961c460a2308154cd961e9a0b510d0482cc25acb19f715b04d5960a3204390d8c863d415160af107198e20414661d069332c28041e3a04311b3c8aa9408820419050c810dc1d1e0f4f056782604171e052d0562827e467222da507fc8283c4d4a307096d2cc6941d8a09c507878d2e40a1d31a59e448283c754a0ee508f183c3a4d4b33111d984ea9617a233309552c29dc14020f1d023f8cc941daa09d505f783b7c2d960ac504fc8ce44764a2c3115924ec961ff22b259e44838ba664b34c502a2836544d8a052d11bc8c492724b0bab04c5878ca624b168309ee83a6c15360e0715e28280408920f6308fb84ff415da04ed050982db41f9209db078d8296c1cb6047107d886cf435fd2bc585008a72452f22d409ee2c3f6408720a59072c8570a738b0a01078e8ac4420c60bb507da84a4c1be926c5850f814fc13f20ec504e283dbc69720fae9a62c2b1413f2220519028287c0a7e2905029783fe4672204010bf48755c3aee0bd1074d82aec16f6328516828c11415160d8b071982acc08160ff306c482e241be23a7907b783fc4141219a307b882a02608b0a0107ec878cc1b320f6f07728e9e467a20da1078d8290413b6053b023d8371c1c4e2f09054883de44b720bb105c186e2c327a3bb89942c3e2414660f330e32838cc09660df104f982a2c13960a0b1d3c83f641ede0e8505c483fc4162a0e290cd14b41617560e3304f982a2c38ed29059e448c4163af20feb050d838cc09662605854583ccc540b046b0f624c8160a5a13e29102ce014680a32f9050f4d016672232f9029f4e01679f20ff902028bfe450f2185897fcccfe4169a2bf91e448ebe257f31ef7050f4cfe61f120b63137c82f14084a0e4905a48138c15c60a2f06e78f5e4217214fe937ccabe475f332f902974abe645f232f9829687bda45f313bf05e74f3e62f6e0a1f029f811242fd213fd0576813b433722909096583f24791210c30f29814ba46f31d570b7b4f5e615d609eb1abcc38cc09660a330bff4a5e60ada0f0d0748843c4237e0ef49b3cc15d408fe38789d3cc2f441dca132519e885c0c1e3609a30e25850a270f30bbf1bdc4a1e615d609eb0719812cc14663a509bdccbce44f730fff06df4eee61cb60f5b078d8266c1b8e09fb08a7839524b73044907b18453c1caa0ba507d283f24142609ed05c183da41ea60f790a9683e14397934b9895988404239e1e3306c582acc1fe61d06979cc3ba4085a2b3907b38d38256730ff5056283e2478b20ee1056482c9c094e0ba7023382b9c1fce051704fc8e0e462920fed05f681254132a0dd307e98e5a464b138398fef84a3c64020e9b076d83fec1d8e043315b08737c130e0d8707c383c6c0936099b075d8371c1c4e0e3b07dd82d1c1eb60a01022488d6451923749075382ce45c9204b104d08374414820fc907e0837041782056d11e482ea47b521a4e91acc280408920f15074a83654080a13a5191488aa472520e9104c8829041f920b090a144c96608aa33690b004f1661402044902738d46414e209c906e483adc13ee040f0740836040866329906c8838dc1df22949164c850fc1d36045b057088a247532053705e88ec641f613a999ad4875e460e132999b8c8a26409f22c9987fc814dc6b52) (ReplayFast.packedGroup 6 0x16af1d294a34e1b7239529869c62342a5e2e7c9fa9c80d41d360e47025f8ad84130e0f1b06e3811bc138a2bb51b5e86a0a72a7315314a9c150c62093153825f899747d060ec515da8890c35053a53825f888741d360e4713c98814c150a28930719827cc15163e929029ca04c576a1a8316b2813ba4f270b950da08aed43506043b05cd8109c3f4628930719827cc151604ef1f49cf7140a1218c5024483eac08d60e6b0599812cc13660ecb050583acc5ab9289385198102c1f160bab071c863147dca14a31e09813bc1d16098b0599812cc08e60a4b05b98cbd44c260489070483fc464592613820083e2409e20af114ee83b22782709cb06e5838cc09660a330be54a04e1d8a04ee9809c3e3c14be09f9058f8397c089e30e29df1c2e642aca31e307ec8ebd4527a3d790545838cc1f162c6c98f1c2cf4318a0e6305d5829ac16460e33055982a2c13960f4b05cc815941b0a0dd91e5682c5261c73f3d1f7e82d34556a0e9b054d82b6c15760e0707238131c1d8e2963021f85edc09ad2963856683d34087e13550b898aed43506106307e189cf41ece0ac505df8890c75860a77025f8507c5aca0f2f05b183d8c76460e430c6282eac08d60e330259827cc1396051b05058286c09de34a3058a814941caa1d6d02a9810a40ada15230ab987a0a6947041507c482d8c16ca0f65076483b8c0a120b1302948122276470f89022483d8c09de12b3149e8808c1cca0b65072a83b241526042915b08c804130e0d8707e483c6c09360fd1029d8371c1c4e0f7b12dc8daf414c92023878e83d8c162a0525072a865c43ada055302b683e8c2a46051d071e8261c1b0e0af5078d8126c146a0487071d8bcd27587040107c482c74142a0e1502a1875e4236a0feb020d8286c1c660b33025983ecc13e60a8b073983ccc08d60fd9021c8a90c4d2a0489026082a0416420559071882e7414520f1914ce4a90e0802338307c44890e08020f8906dc8f60c0a861d7907f58286c1c6604b304f982a2c1e66046b0f628ce0e1ce2057102444f60e097e040107c48b5947d060b71079b815942bc93e839d418b5b4511a365d02774ea0e08020a0107c48290c318a0bab07d5811ac1cd60e330599812cc13660db302b98272c1766054b05058112c14360eb31c01828c408a20e51054083b241c820f71052083e8415ea0dd504e08276416320a390f668159409dd38038200828041c623dfd05208388415020fe1020886f2c14720415053c4f7f608020e41051a82a0415ea0f990704812d41d413efd9d5e83d9c08020f8916be839c40ae204f71e7ec14040a92049705628623409120b3104f982fcc1c6604b3053982eac1fd609eb0c628a8f459592d7d85628c5f4177e188d0a978135a62fb0bbf173e8135a7cfb2d5d0bfb4b9f61f12263d0c4683cc416621f6f0ef7875e4577a18c505d5811ac1c6604b307d9827cc14162e1d0ca0828a43f1d2bbd820083e24297e266d1a5682a2c1d160d8b071982ccc1566047307f98bf726d7b0f1d1db283d8a757b17b7021f4aaf609860ac307be82bf435352cbd9b36875e41fd60a1b0719812cc15162a049f9ec3d9c135a09bd1c5649cf61e3a162b06d18371c08ba0f1b04ee8261c15ea04ad070e4a4f613960dcb0719812cc146639249b1ec2b344c7b39dd147686312547b09f30f1d8ee72447b0a890ec28e0f2587b24ed06e683afa487b0431179c4e0f608020f890738815c44d6a049697eecb87414920a291f0e8c8b257bb27b90774810fc09ae0ecd1e0e4d7765b5a0a55192e4e776159a39cc94eec8e74150131dd8c62812f417560fab0235839ac1c660b330259826cc13e60a8b04e583b2c14160a1b0759875e45aba0489050483fc42b861ec119aec37641e4a0e85058a4b57608020f890578813c415020ec9052c873d41e0a0dd89b2ece9b46be9265d878f810cc44ba325d85ca8ea7244bb044907b187efc175a051d04c382e1c1e360e9b058d8291c1c0e170e93cec3d3441593b9d84f9845f417e5339d85668f9d2473b0f89052483e444d39359d85ab82edc143e30ac94cec100415020f110590838c25d3b0f19058c8558a4d3b0f1107184ea763e9e0e9b09ff4ca764dda0ac504de836e459da0aeb0775827ac1bd60e330599812cc13660f0b05858262c09e6107e918ec2b14137a09ad12da8f39409ea0e330a74828cc62193e1d8290812225c3b040107c483b241e220fa902a081222443b13ff0fef4f076137a09ad18f64d07608920433053182b1c1d8e0f1b074d8276c170e13ff0c604efb6142a0e15028a875e4236a0a1b070d812cc13660f331d664c7b657ea3d7515664fbb615a60ed3028a89e324ddb0b1d05b18267408fa0a7d0f4282aba59db0b1d089f82d8a49db39cd0f828a3b61756046b0735838cc096609b302b98282c1d661cf699b6cbce41bad236d979c8295a7adb2f3907eb4b5b61fd60a1b1d7a838cc096626050217485b6137a09ad1b3c4b9b6167a04629b36ca0047559266d9dd682c7274db056505cc82c54154a0b250c0a4b1b616c60b9902b282c546f5a0ee30b368120c21920b429bd6c5c041d4a1a749dd6c28cc2bfa1a35071982f743fc12dad821982f34435925ad86d285f4434bd29ad8f198528c1b5d21ad901a8583c1d360e0707238e712755b0ac30d2083df415fa16229e56c141414092cad8fb083d42695b0fd915ba810e2715b043313328eed2615b39cd10ba482b6685a30cd020082c7466ca0b31052881544205e322d071982bac0986107d02818106c1c360b9d0599826cc23f60e73070589732645b04010519829cc081625cc9a16c10041da61d790b618cd941fd6041b070d838cc166609b302b9839cc1c160b310528815444b9b3c3505404e7363ef63e750ebc83fac1c360e3304d9815cc759b0e0b0e7b4ab361e8a2b4c9966c14547b1a1d7907f58286c1c6604b3079989d32619b05730279838cc13660deb17da49d360ae60fcb17c64ad3608020b1d0daf857ec29762f8d07e5810ac1456052b097e838cc166604b304d983c2c1756)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8692a3c3ffc428e0eff07af8ae1a428f3647058b8e11a5c8f0ddf12234d91e488e0ec31c234e91e1ffe0ee105938129c13ce0fe7028b8911e13f2387a9c23c3ffc570e0a6704db8363c0abe0f5f056f8377c520d2b879c7d815141f2a044f158383bdc1f1209f9195d812f4318a0bab07d5811ac1cd60ec504e2838cc166604b304d9812dc166e09f305458272c1d960a0b050d83acc5aba1d791a054ac1e09ce360707df8c41c720e367b06fc82b5a720f0a7f1483c27e45b75310787ff813fc1dae0df911034d81e1ffe34fb1e03813fc13f2220790ad8caea780f2ffb07de827e4657618c50762827141dde30b307374bfee4ff60bdf167d49fee6df60f1d07b1815d4469616f7058d83c6c158e2cfb04e18370c1bfe2e6d04fc8caea6df732fb029f83cfc13f236ba997dcf3ec13f2227a9e7dc27e47d752cfb84fc8ceea69f70d7f04fc8d9ea71f709f90227839dc1f7e367b05df828046576237b07c083c5c7cf5237b87ff895ec13fe04df1cbd495ee14fe387a9cbdc26f41ffe0e3f05628f32a7cf709bd05628d1ea6cf70fff0773835dc1cfe0f7f1c3d489ee163a0a9d074e8d6ea68f704171e658159a70f733bb0573825dc149e055f05af825fc16fe32bb04de89b6a67770f8f023f83d9c5b770bbf18dd4d6ee7376043110b64e6ee13ae0ecd194e4c6ee5d7609bd155d4faee137a32ba975dc29dc6d770e5f021f8297c59552abb85628cb6a657704e71bed839dc1f1e0fbf13dc88cec15ce097705af83dfc15ae333b075689bac0aea26da999dc86cc4c15233b853b83c741ec6383b07b3890ec0aea343b04e18370c1fc60fd7076685214739a2c3d075f8d0740a8a2e7c9a1dc26b44dd5243b853f8826a70770ead101d8145c7dd5203b97ed815d47b352fdb86d68fc6a6fb72bdb0538825dc75b52bdb873b83d8c5bb604131d6d4b76e1ffe3adb05738293c16be0e7f07bf89b6c0aea09ad121e49b6e51360a3e9d6dc2b141f7e32db853b8113c4f7220db02aa8119c131e0bdf15ad8896a41b70a7f07b38297c66b60f8f13758ad6e135a315a99adc1004163a057518ad837a417d20fe90e6b8e96a62b7325b104d4856e1ffe09c50762829bc63ba0aee9d2dc15d41b5a3cca992dc3ab444b70fff1b4d815d473363f9b053883ddc487a259b054b4fe6e08020f8907ff8f66c1ce2057105bb890f444793d9b93dc89bac7ada259b87668c9aa7337040107ff82c04164e09e7028b88daa6d370f67053b8113c7e360e77072f83efc1ec6389b05f188c6a7137231b144dc3ffc59560e7e904dc397c4c153f1b87ff838fc1f3e0b3f051f83edc1e7e3f6a918dc9eac1ffe2e1b020f83a7c173e0a5713758d9e41b5a274a970dc3c741ec60fff15f583e7413860dc304ff83f5c08663679079f836b4469616f708f182c6c13de0f1b07628521a57d70fff1ef58bbac1b7d3deb87ff836fc1dd20a9707eb8155c4dd6057516554fbae1b5a26ea9775c9bac1b5a38ac9375c8dac1f3e0b3f070f828fc171e0e671fb5837e416ae0ee91c56810b444d53f6b9d05889ac169a359d071683f7c3ef636aa91b5c90f44cd6236d04cb8149c66da0ad7143a889ac715a09f919f98af724cd70df9076683d9c64d732cd18f6489ae1d5a0b1f04fc8eeac176e053f073389eac16ae0ee9021982b14711127ab85628df52775735ab05f38b6ac08620ecd11064b6ae6cf209d69ad5c90f453560f6717554a6ae08020f890738815c444792eab90d98135a6d573f2b073b83efc09ce34ab07bf828fc59570dad13054d2ae5156274b053f8a82a51570ead186583ba459953f2b8269828541c2a05150ebc846d41fd6041b050d838cc166604b3028582a2c15d6048b02358cf2c13ee040f07db836b4739a0a9707748912c597a3af5021c83f6429460537025b8a6cc2aee0b370772896b41c6d33cb98e58159c65960ead1df68135c1dd2042d10a44c72e08920dad196582f24142e0f1711a5869dc526532cb93a58bd2c67e53ccb949988d2a599730cb06d6810cc158a042d16444c32e673a0dad0d2b82d5a5e970d7f07bf8982a4e970fff074f8367c173e284a91a5c29fc1ffe318b10a5837141f4e0eb71aee82a7a4297047f07ff8c92c082e0ef704cf8d77409fd324b84fc8139c7f1627b9073b8e12a489738b31f594e12e6bba284b855b82a3c1fde260a9fc5c10041ffe0f01024082c9c174e09e7132e82d9c5b5a0ee910c582b14159a2a8a98c5c2f345615218b874b8395c0a4e049705eb8275c4c152a8b820083e2471160e7102b883d241bee3cfc9c45c822c1c2e253305eb4822e08020f891305827841bc2148d02934ac2e1ffe04ff077f8279c16ee054f054f83d7c1f9a0ed706fc83ffc6c7a09cd055f4982e137e3a0b878f8a82e58160bcd0ee18d8f442e92c0b9005810fa6817048907f8828241d9215c319ae4802e4a6635dd1df9810cc46f204d69df9c3ba44a6604d699f9c134c0a2a1d7907f58286c1c6604b3054583ccc08d60f1d07b188dcc1cfa097d06be863143d8a1e330a51810e41fb20eaf0777839bc1c320d9914d983b941f9e0bf906d28624413712373878e83d8c44e60dc305e1863143d8a1e330a5183f64135e09ef0dcd83664491219fb0f5e489ce318a39b30f62878cc2946043907ec86e6c536635b316d987d9416ae0557022b83e5c7266172d0d2f4b6ce78663eec9ad9c3ba426ca30129cd9c26b4672129b382008ba74163921b3876688c727d670ec504e2812dc166e30b30c628a6b475ea098b0ebc812cc13d62abc9c59c3acc231a1f7a9859c2eac1f56046b0735838cc166604b304d9827cc15160ecb050583acc7cf9253385628d0ca72671b4118094a4ce09ce3e33021989ee27c6727b907c783c7c646604d7052f890ca6467052d077484f8a7867363d13ce8eb0a6867047f1219cd8f461a60b4d07a6810cc4da60b950da084ffc08760e9b05cd8391c1d8e2bb50d418109c3f4636bd17698a54c77c604ee9769ceb0c71a6046e9369c80d41d360a9b07038391c20c628d31d618fd4c71a7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xead022783ffc4f8e0a6706f38105c162e0dad1e7d8159a4f8f0fff10e3826dc1eee0ef707fb836b41f6e09bd195d890f41bf20a9690e3c3ffc718e3ac707618911c1dfd3ac787ff836fc5c8e2cc705df8f3ea598f09f91c3d836b41e7d38c787ff83ef415be0bff057f8f3ec1b5a0b3e93a3ce91c468e0adf05ff8ae1a468f044f12a3826dc1fee) (ReplayFast.packedGroup 1 0x1ffe292704f482a9c146e048f02a782d3c099e24469493c3e241ffe22270538813241e4e043705bb82bdc17ee24469113c2c7c4e8e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124)) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 25, 32, 41, 65, 84, 87, 90, 113, 120, 152, 168, 193, 207, 212, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 60 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 212 ||| 2 ^ 249).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h25, h32, h41, h65, h84, h87, h90, h113, h120, h152, h168, h193, h207, h212, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b4 b12 b16 b20 b32 b42 b43 b45 b56 b60 b76 b84 b96 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof (Packed33Bank.R1.main Packed33Bank.L1Proof Packed33Bank.L2Proof))
