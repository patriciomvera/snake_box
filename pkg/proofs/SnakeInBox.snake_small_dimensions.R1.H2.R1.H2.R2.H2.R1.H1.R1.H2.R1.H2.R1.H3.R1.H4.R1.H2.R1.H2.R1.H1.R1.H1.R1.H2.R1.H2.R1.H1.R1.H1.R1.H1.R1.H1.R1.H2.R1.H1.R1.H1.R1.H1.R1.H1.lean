import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(48,true,true),(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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

end Packed34Bank.R0


namespace Packed34Bank.R1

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
  (∀ z ∈ ([(60,true,true),(48,true,true),(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,true,false),(48,true,true),(35,false,true),(11,false,true),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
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

end Packed34Bank.R1



namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 97316511015053)))) (.fork (.fork (leaf 97316511015049) (.fork (leaf 114909770817679) (leaf 97316510998665))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346057)))))) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57728185999399)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 57728185999369))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 61027123585039)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 31339638464533) (.fork (leaf 64325255864357) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424767508503) (.fork (leaf 34638307581975) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))) (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630151012359) (leaf 98531217821735768226848834))) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 1646665))) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107668906181)))))) (.fork (.fork (.fork (.fork (leaf 128107668971721) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 59929625468997))) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 112713566560397)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 1695823))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 64327672078421))) (.fork (leaf 51133264076821) (.fork (leaf 64327403610181) (leaf 48933972254741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327403610133) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 135804653068487) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018337)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129722695761)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528440164409) (.fork (leaf 66528306077785) (leaf 66528305946681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 141303956283625))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4292895) (leaf 4325663)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))) (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4276537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327))) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (.fork (leaf 4325727) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))) (.fork (.fork (leaf 4309359) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063))) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13691347020))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 1925235) (.fork (leaf 37716295688) (leaf 37850546188))) (.fork (leaf 37984780302) (.fork (leaf 38387613732) (leaf 38521847846))))) (.fork (.fork (.fork (leaf 38656098346) (leaf 39193231434)) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 4964915)))) (.fork (.fork (leaf 5046879) (.fork (leaf 41478251061) (leaf 5128809))) (.fork (leaf 42149421623) (.fork (leaf 5145195) (leaf 5210739)))))) (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 5292669)) (.fork (leaf 5309055) (.fork (leaf 5374599) (leaf 5390985)))) (.fork (.fork (leaf 44297167421) (.fork (leaf 44834103871) (leaf 44968337983))) (.fork (leaf 5489301) (.fork (leaf 45639508545) (leaf 5571231))))) (.fork (.fork (.fork (leaf 5653161) (.fork (leaf 5735091) (leaf 5817021))) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197)))) (.fork (.fork (leaf 6161127) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30e98600821f414b226690b838221c3bf608070afd85f9c2b4e080304dc8770c12820cd90410830bc2c9a1fa30eb68c7424cd30c01043e8f184575209b90ae1832bc6be21dc104a0857ec3ff61dfb040385c5c132e3809062e822ca5753087d04018305c3c0e1607161487bb42dda151f058f85e8c3c2615bb0545875ac42213aa990b0832bc18e236510b76823f4163e3df1051d4e2a610021f830f5c823f4195e0aef051d87a2c3a960b6b05f5895224653087d046c87b64185e31d105318547c70621eed04018f5c4585136298f6c85b647453080304dc825026453171b0f098762c2f752c298600831c414e21ea104a087d447fe20c2e9fe4c2f0c552237c986578a3247b92210912248b84413f13dc98600821f442121e5d12248e92413f20aef04dc8570c16ca0a6f0b6c8ab26128232c98afd87fec3bf608070b8b8265c7193380904594a32650920a030b018240c100221091224827e415de214905458552c3ad61deb12a4ce844108a09a50e90828c24293166b0f7585414104a259106174e9261802087d18448200c2b422c498bf38d12642a20cc89224c5ae43d7230889424cb8241516166b059d89a244b420a3b0f458752c16d60beb1d0882114163e1ed10b76831c42e0e34810efd829642fce25b09344c548c3f06084306218c224188a16b90bb582bbc2b1617eb0ad24c2261802087d10848797413f238b1040182764170609410afd87fec3bf608070b8b8265c621338090659484263cba35b09f04c29746b612e098eb5830ec11fa08430b218311264131e610fb0826027813380904da4b0262f7634098f1a8762c2e35380985598222c4011300996408205a40131f0b0a794ffc6172208d11ab8882424fe315bb0f094efc67da20b0495f8c7a2c3cd533f18b6c87b6466e13df18f4582dac422135f185d8829c43da208450eb582dac15161e8b0add828ec2c261e131eb085b8c163d3cf184038541a59e31ec90b8387c1c3bf617fb0bc382f1c3f5216550f824ddc61802087d066c82b6466e3094104018f5c62c0e1e07060b4d5c62a3e1dbb053187a2c3cd60b0490b8c200c2e0e2e718efd85f9a6ce308870538499c62e7236509d38c7b742cc52a71847e8c9c615160c3a9138c7a2c13d53c718b35879ac15161e8b061d876ec11fa16130aa18d9425f630c8b05458312a4f630a59066c830bc676309050a828298c3aa12db18f7c8d6c647223d3092d8c200410fa1d451d0882114188a0a310ef1874842a0a0c2f056c8236410060a6f0f5c8f0c415dd38b1860087b242fce0817060b877ec100e1e070b8387a1c108e16071d184f4c618021ec90fa38331c158e1dfb04038281c2bf6178704438761c74630941066482b242b822d509e18c2d9413492c31851d87a2c16d63e109c18c20043f0608fd0657830ec14760a8b0f458792c2cd61d4b05b582414108a3a110ea882804146129d18efd87d1a63a315050f098fb463cd61e8b0edd4db462a0609329368c7b243ea21ff105d88321410321fa905fc8311c140e15c69468c30043d9217e7040b8305c3bf608070f0385c1c3d0e08470b038d2825aa31ff110504d5461186080292a8c7a24199139518545877aa52a30ac90bf3885463bf61e869f28c238c195d2e51847e8d94611c626518b09831142b7632518545875aa44a316e306574f1461802399104a08858418e21eed0b768547c163e2fa10add82a2c3ad621111ac888e463e8e314116c8c77ec2f0d3591855187be24b2308d905374e64679821eed0b768547c163e2fa10add82a2c3ad63b109548c7514195d32918bf38205c3bf608070f438211c71230cc91448c22243f5130918fb1823f241231f510468830bc2a3e0b4519a04ec462bf616071e60877ec3c0e16ed0fa38305c163e2b610f7c8844610723e119d08832ba5c230aef05b287b6414dd3a118ea285b8c18893211843e87a243c1a0cc90f438261c3b0e1dfb0bfd8281c2fce16a705638769c56c209f91810879343dda17830b7a4d7861802170704438d2043bf608070afd85f9c2b0e0cc715b08332415921ef90be085684128134e18600875b478c23cc10b83877ec2fce2b611bb0cb484604209409db0c26e410052b61843e8328c2e4608029eb0c2bb42a3e0caf0bd18e58611c608fc94b0c2bb46301316194308584a42c315311130832bc163e26618eb585b8c151632618add8584a44c31ed115d04f1863ada0b6d0bb682c7c6302151e9430c26343d1a1d7504a1823f25f4316130f0987d8c2f4608fc95d0c54c4195e0b1f0b71859125b4317071ad0c77ec2bf525a18be18308c11f929a1860087b243e8e0cc70563877ec100e0a070afd85e1c110e1d8718a08d28619920ac904a087fc43ea220a18fd48206417612f218bfd8241c184127218b64855743aba0bbc9990c5b24176617b30e944b48618023a2105648561c3b0e080705038221c3b4e0a7105e08553274430c010ae087f0444430a7118e08553258431ec90538831c415a209310fd44c08618022dc106648561c3b0e080705038221c3b4e0c7104d0825325b830c010b508768473830c7104a68c706110e21c184038569a7d83087d0f918748c100526c1860085c1c3d0e0c710b5083322798315fb0ffd877ec100e17070f438211c41830cc905648bd063d920a71063885da410321fa899a0c5db414c61e129ea0c7bb429ea154c9aa0c7db41246168c9ca0c228c1646080298a0c30043d920cc705638201c140e08870ec383324159216a1044482ec42ed21fa89c20c30043d0e1f470664827e439f20b230ad0825045703087d0afd8581c3bf61e070fa38305c13f208a304014c60618021ec90638829c42a621d311d40c234415a2328184a088a063f521ffb1640c201c108d3481843e85c1c110e1dfb040385f9c198e09f90e7c82b0c194608029580c20042d920c9f0f2f87f7c4c013501843e82acc2d4615a3044285cba42030c010f6487a4413220bb09300c26043a52098b0ac5828aa440316c90617874bc3a513401840085b241916082b04c08217c3a51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230d96248fb027a1b0801043e8d7d4198a0caf06178cfd4199229f50f438561c141a0b8d0efd8201c163e17e7044385b8c100617b10b098300c172215bb1e388241415161e5906458260267eb16090b4482bbc18722eb49afacbbd4171a39f58f448a7d6199217a10f43877ec3a0d2ef58600821f44d820c710efd8221c2fce080704018561c2b4e1e83066487684149920f58f6482b146bc234e115b085f9c102e38b10efd8201c3d0e26c104238aa4419921eed10b0822242a3e0bb111da87ea274eb303505108b1d42e9e0ac516d84b1d610fa174510da82bbc2d120cc90f4382e1c3bf61e070bf385a5c152e33b596da8200a476b0b9106688b0e25b6b0ab31c04832cc11661f9318dac334c29e521b58bb28b2d44aa12eb58400826943bd60beb054587a2c3b56168b1cfc4b2d610fa1e870ec382e1c3bf60a070f038741c2fce16970ed382a5c10063d4106018547c2eda313510b087a243c1a17a0989ac2004104608fd061d824ec70120a8b0bc5832cc3dd60b8b0b498314c13020a6f0aac82092606b0c01043e8b6546b6238b10f7c8200c2e9e0c030ba28e15452aa09410aa08b4843ada1eed0b768547c163e348505778cd545eaa09a50ad2858242ca634d5866487a1c170e1dfb0f0385a5c152e38c897aac2fac44f21e8b0411828ec11f933558400824e43c7208fd04c089556127639558bc582e2a52ab15fb0ffd877ec100e1e870f5385c5c132e0cc9043e8cb2470120cb30ec1822743c993855860085d9419ca0aef053788e5412821ffb1bd28ae56100e09971c0448e561812248505644b65610020c010aa283314158a16b50657830bc2e9e3f650b1c828e418720aef1a8a8af9410f22b1504a08550413020c8b05458792c2cd615bb04828cd043aa12b15843e8581c6f4a1e07060b8200a6a2b080106008588c5c120a79047e82a2c1476093b0b3587a2c2f1609050a8282dac17160b9105318778c1302151f0b22855043dda1ed104a08b6842f612be58600821f475ca154104a0857ec2c0e1dfb0f0387a9c182e08031ea08547c2eda31f89d72c200413020c8b05c582a2c2f160c4b0ed5824ec2dc208fd04ac853e27ecb0c01043e885943d0e1d870efd8281c2bf617e70ed38250410060af51ea08f5142a992165866482b242c12326518d28269471720aee9932c30043d921765067282bbc14de386586448a19610120c09194048196108e16071382825026f4b0ab30afd87fec65921dfb04038334c2e2e09970a7987e4c196529a596c887ea2634b08010ef582fac2fd60a8b0f458562c3b560a3b05a585dac742208450622828c42c4208e3047c8fc962c4608fc9792c30043d9208391f628b7146c4a0ac50edc82d1c2e8e1dfb0bfd87a1c17f61f8706648b7e415913625843e8cc647162174f040185d14688a1765067282bbc14de3bc50f4382e1c3bf61e070b4b82a5c5c893bc586008332415920c6506048ab225b8b25c51c588fb024b8b0ac50edc85d1c2ff61fe71f604fb161802087d0ad082e8419921e870ec382e1c3bf60a070f0385f9c2d2e1da7054b8200c5c8a15450662832bc185e3ec11ea0825347a8b151f0eb685bb414c60b1f1d0885b8c3ad6327905094b9166632174f0ba28d11419ca0a6f1f608e02418a60cb29a22c300410fa2c0505e18208c2c4608fd051d87a2c16d60beb0f2e8c414590a15a105d0833243d0e1d8705c3877ec140e1e070bf385a5c3b4e0a971542c200c70121e4d0ec1832ca590b3d051a42ce2e4490b1e8705c3877ec3c0e1697054b8e0243da608b29382c7b2419920ac9064487fc43f513d05857782ee4134a0b470b048d122520b1e8706644c4161802087d0ae18cb24540a094119028b482540b30211902c32bc2dda3a11058f4b01643b23af90b838221c3bf608070afd85e1c2b0e27f89bfccafc4175527f9852e8efe618021ec9066482b242b422df984a087fc44bf30a890fd44e7e611f228590bbc4c7e614c6334118e8856ec12b22a70937cc30ec11f93af984008300410fa3c611dac8d764687208f90bbc85d0450f21f830a7e8770c6cf20a711614857ec3bf60aa70f5385934178216f518c085b44163e0c2f04ac8b0c411f936798b7682c7c195e26611d084c9e6151615ba913cc77ac17d60a8b0f45856ec14762fa0943cc200418023c390f7685bb42a3e0b1f1d2c858842a4230b9061782974697209410afd82fec3ff61dfb0bfd8201c3d0e17170ba38265c19920bb91c0483194116534b98fa88d7c4195d38b984c482974199130b999a088e642cb209590add876ec2f760a8b0f458762c12b6175b061d85b2c19b6171b047e85fc43c6a1f630fd682eb43d7a16bd0b66888e613da091c9e1ccd66458512c3991cc830ba68731dab0bd582a2c2b160c3b05dd8584c3c263e51047e85e8c3f46151f06178f7663dda2dd98b68829c26bb3087d05618836449b2098304014876610020b190f1a8546c16360a8b0ac58322c2f5608f9166cc59842ec20980926cc21f441b2080305418b66241b30c171c588781c109a160716144ed6618020a210f50831c43dda16ed0a8f82c7c72b33a590bbc876ac2f560a8b0ac5830ec17762fa09d2cc200460b22fa1061d824ec1516178b0ed582e2c573128598ba08260260b308010add82eec1516158b064585eac573309810ba0823e247330a631df88cd025b3331991accc2fec2ff617470edc4a66613120cc898ccc3004585209410f76821342a3e38990efd82d1c3b712299860482b24184209870bfd8241a71331e870ee383324159226d10604830bc14de0a630b2c8c74266331fb91fe482a8c55223be9160c8886414de3e191f04827e27c330a59120c87b643bf617071e308aea44651221985b28912415dd2c19843e853f47b9124198afd8f724180209d90f6c8250414de16b905b282bba77d3087d12748e2a451d22ae90b838221c3bf608070bf385a5c112e08031c0482e0c18ba0cb29d74c2a2c3bb52ae99e308eaa4611122e985458762c187617bb17d0493a6180630e91474c842413f1) (ReplayFast.packedGroup 6 0x1d310efd87ea43b8e2cac9c29c5fe4162208011ede854d42e6a0cb5056285ebc2b9e3493041a828d4483a082b051582a2c2b161dab0b35858ec50da24230f2c85de429f216390ea0823f43f4617049a49c30046146333d1a018f38c5d8615410f2c825042bf60bfb0efd85fec3d0e154705138219c12ce0bd9130985ec43cda0b3d11464b84e3a521cf10aa44984e3d921eb10e98874b4165a1fa90b3a821a411d23fe30bbc830e471721fee9ff1c5b243b560bab0bd582a2c3d16158b0415875ac18761d7b0a9d82c6c3a522dfd0baa858e43c6a08fd0f4a87e8c19061f6f0b498229279c70c010b6487b242fc61fe31d7e8a1b42d7e0abf0aa08796418760a3b0b1d87ffc12820a8b0f458562c2ffe15fb0b358546c16d60a2b0bcd82ffc3bf6174d0eff8551c197e15ff05ec827fc2e7e1eff0b7f82bfc39fe14ff047f87dfc16fe097f053f821fc2f7e3ca30bd887b443a62207d0fd4825e410d2153f0e9487afc2eaa15bf0f1a85914180a1d3e9e51c5b241722228d0b8285ba43b2a1d289851c7b242a620a0d0b368799c3ace1dfb050385c1c128e17b1056887ea411120b3d0f0c4a48e180217870fc38211c3bf617fb04038219c12ce1ffb189e8f08e128215310506859b2484708010a8c874642faa0a35120e8ac0410560c2b0515828e415161e8b0ac5876ac16d6163b047c85de42c4209591cb0879125d8708010f648d00c5906333d10c187b443d621d310fd4821a47c86098115808322c2d16098b0baa82a2c3d16158b0a8d856ec16d6177b0f1a82e5410e60ae30609828142c893e438b64828e47f0617791fb6876ac1516082b0eb5875ec3a52207d0baa82b8c3c6a0b9504394fe0e18020a590b2c87dbc101229830efd857ec12821cf50e968308479e20a6694c1c7a1c3cba0ac890c1c30042f6208d111468250417f617fb04b382cf43cd93c838bee821ca590708010b6487b24144215310506826042cda0c8b04c58799c1516158b0efd859ac2a3615bb051585dec2e0e17b105c882b443f5216e90e94876543c6a1f5504398318c18260b8505824d00e19ca17650ff78797457fa1531050685a242cda0cc910a88799a57fb0c01125687a1c5a7a098696fec7ac440fa1d2d05f18f7b415c61675047e821cc12b2159306414ebf610020c0105e185f8c3fc616bf055f87ffc2ffe0bff0eff857fc13fe1eff0b7f8f8f47b7a17110bf0858442b9e0941143682fec3ff60a3b0b1d824ec2ff608070f458562c2f160967042382dac14560b8b04c0820342cda17af051c881f62d921ec90f68874c43c8a1fa90baa821a43a5123bd9d5e87b227b7b1ec9195e854c4141a166d0f338259c3bf617fb0b8387e1c63023abd844c82a643f5132bd860087b24667a3181044c82a64451a1fa90bc38211c3bf60807043387fec3a5a2b3d8e7a82502667b0c010b8387c1c5a7b1dfb0bfd857ec18ce0941189ec73d411a21d2c9f1ec200418020ab5065a82b142f5e15cf1436830ec1476163b049d82a2c3d16158b0bc5876ac2a360b6b051585e6c1716241d0ba682604197e0a21051c82bfc39fe14ff047f87dfc49ba09410b08873d411a21d2d063385fec134e0c5d0aa6493762bf60bfb0ffd877ec2ff608070f438219c2e8e09670423876e43e7e1d7f0f3f829fc10fe17bf1b2e876c413621d2d0ec6859b26cbb2c5d19ce833942eca1e5d06648a8b415912c5d840085b243d9216210f22855542eaa1e5d066487fbc3a520c89043487ea2673b153f05bc87afc137e15bf0edf82efc3f7e0c7f0b3f855fc2efe08bf0ffc820143c6a1d3f0ec287ac4167d2c9d86008f3045a4209409c4ec5b242b761dbb054587a2c1056152b120e874a412a21d68998ec5a142e6a0c849e8ec336413f12d1d854585ebc2b76291c9c8ec2b142b9d291d8f098584c3f460c631d0e4b8761516174b0558498763da615649d0ec238c15c6321d847e8887610e6163b0ac585dea683b0b850efc490762d9215190e8c874a2603b082b0515878ac1516158b0bc5856ec2c7608fb16f648fb63bf231d09ef6c238c2f5d2ded8f098584c3f460c6314f6c23f42ec6087290f6c2a2c3b5614f89776c32846a8136ed8a8d85c6c7eda0a8b0ec582564187617bb047e8238c2c2538ed8f4a859647eda1e349076c5b8c3c893f6d8a8d82c6c1516158b061d85eac50da177891b6c9ab417753d6d8ea285eba5adb16c90b358546c2a0a1e350efc8755414d61d290ec5858aa4cdb0a8b0a8d4e9b650da2a6d99388546a64db0bbd1136c78f43a513c6d85458766c12b60b4d05d64e1b616a208b09436c208c7e49306d8bdc85be240db155305d24feb63d160c5a97d6c776c17b60a8b0f458766c18b6174d05164f6b63a5209d104c04d6b63da61e9c92d6c28f4153939ad84068777c5d5a0bbd051e8eab25d5b1ddb117487f6a4d5b158b0f3d4eab63da6169c9556c762c3fb532ad8ac585f6a455b17790490853e2595b165505424d2b6158a09f89256c300419920ac9151689b34665a094106048d21418dd3b2d8aa68acb63bf61ea69996c21f42bf61ffb0b03877ec100e1e070b8b8265c182e080316da8e02419660c5306374a8b618021ec90fb78e1943fdd2c2d860087b2410fa0ab30f898224c15260cef060f8af341992386505644af3618021e8704c382e1c3bf617fb0f03857ec2c4e0a9704a085ccc181208b50f9249b36551a2acc9d66c7fb43ad12acd860082b24519a09410604831bc4e0a38cd98048fb02519b16071866c781c182e3ec09fa6c20243f512f4d860085b242a5215150e8a82c542e2a1f57066b87edc18ee1d0f0b878287c2c3e0c9f0b4f87a7c17920c2917928e9d4178620f50ba785d14691a238d0bb282bbc7d8217e7040b8305c3bf608070f0387a1c40c9238d918685824551a29990577832bc187231a504d24863619160b8b054585e2c2b76093b17d04aa363d0e328d8efd8b232451b0c011d4087b22591b17e71f604d23614423b0d138682db4163e153105068a7d467ea0cae9386c85847a193b0d8bb282bbc2d12))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b0ec5830ec3af617bb0468830043d92258704a0857ec3ff61dfb040387a1c108e338705b487c643f5133878f648797419920ac90bb4897e24b0f16990f2e82b446af61e0d04a682f0c5bda29ba9343c2974450e29ba9543c2a2c12b5328792fc83322450f1699046882b446af62b070efd87a1c19922f07054488a325e0f0c01136087684158a3a069583c30043d9215fb0bc3825043f5209310444833242b0e08070443831c4158a3a7b1d03c573c2f5e094d05e18901a780f088706648201c2b0d2407948e856ec3b760bbb0bdd82a2c3d16158b0ec5820ac19d61deb0f3585eac2e36277b0efd87a1c15920cc90b0488bec2cb21e95067285de4120a09850f1a48bee2d8a28fb1516855541872176504d24a3ee144216890ff78555418721765175a49dee2d921ec90bc387ea42dd21d290aee8c2aa6af70c010f6487a9c3b4e1dfb0503857ec2f0e1d871c488250274f73abb06004a9ee70b6327b86458262c17160a8b0ac585e2c2b76177b049d8b7b240f70c010e7a857046f77154d05648eeee3b4e0a070ec34ceee151625ba91ddc5e7461753dbb85458762c3fb625bb8bce8b8cc637529bb8b6885cba63771fbd04ee8faee74b617bc975dc7a9c6b420940935dc5e7440353abb8afd87834128132bb8eed87f6c15161d8b061d875ec2f7631ea945dc5bc43ad130bb8b648b8cc3f7a17bd04ee89cee3c7a163d159dc74a410e61e2b0bc5823ea5a772cd904004d4ee55d63e6b0f0a8d56c156a16b51b1d8e4725c771d4104c04d8ee180216c9066285cbc2f5e2cd31e2d8219c18ce0a670efd85fec100e15fb0bc387c1c130e1f17058b85ec43da230db148e856ec1516082b0ecd8256c169a22db0e948956c128215310eef85b8c3c7a17ac916dc7b2410d215dd0fd487ef41032159d06644c36e3d920bc30f2e832cc19920ac90529820647e99335b847182b8c7ab708fd05d1821ca6ab7229b1bcd4956e3d9216e90fd487fc414ba0ac89f2dc78ac2c7a178b047d821ca74b716c90415875ec44b73c330e944f16e3a5a0b2d0e7a85b744d55385b8400831843ac20980902dc319c2ff609a697cdca2441281379b860085cc42d320a710f838ccf42ff60a210ac082f1c18ce15e70596898cc2dba172f13558b34c2fb615e10ac58592a453708010b64832f42f3a201b1e0d8776c1516082b130d829c43e0e333d0bfd82884178e0c670af382604165a26330bb085b74187a172f0ae7821a470961d28930dc902c477a0b2d0bc38886e3bf608669e0dcbd4c43d60867120dcb6444779381b84008558410c20980900dc5b241916098b05458562c3bb60a2b0bbd8b8cc3f7a17bd1af5c88cc3a5125eb8f8c832643f5129eb8485878d263d725a116f6487ae5ea60c670bfd87c1c14e126eb84ee8ebae3c1608729575c2464483a082b0515878ac1516158b0bc5856ec2c7608fb1cb5829c43e0e17fb05e38319c2bce26330b978b7b417861e1519f94e5ae198a0ac50b978fd4c2b9d3e6b860085b243d920cbd1c79874b4165a1cf50b6e8d8ac63561d6513558776c1516082b0e94821a4187a09e70af3877ec2ff615fb0bc387c1c12821fa91205824c42f6131ab8f0a8faaa43570b9d0fde4faae795633f3115589aae3f7a159d1f95877ec615522ab91a58e47279571f8d1f95877ec6156234b05518573a61570bbd051e8b4aa7e571ec9065e87a1c5655272b8e948ecae2de215489595c279c187a0c99047482b225a570c010afd82d9c19ce09410af6884ae3d121e0d054e4b8ae2ff609869b15c5ba44a96172f0f0a89b2c198a2bcb1fe58573a685708010bce8552412921ef10f04826027f970aa319f94bf2e178e17fb046349f2e129a288b0b364af2e3d92234b067287dbc10aa0a850ee382f1c3bf617fb0bc38261c3f520c991a3949b2e18021fbd05de85674147a1e3d19458777c2b1a0c6d04b38559c2ff6080705fd85d9c2dce09410af687a241539234b8eed82a2c1876286d15994952e48163a4b065a8f6f43bbe1e3d05de8b34c2c2a15ce9d25cc22c709615cf166987ef42b3a328b05e18d74a70970ac51ede829c43bbe08870f1e8201c177a0cc70eed87f6c15161d8b0eb5830ec3af617bb16f682f0c5fe61ef90ff7820e43aaa17af0418883b265170bbd051e878f43bbe348b8406831b4129a288b95968799a61172df305e18902c421615cf166985d943f7a1fef0ace8cfcc2d6a350b9c5c87b4c170e08b30f0382a5a42170ac5053885c1c110e1dfb0403857ec2f0e1587066387be43cba3bf89205c32f4153223bd061e85e1c3bf609e697f9c221c667a08070b5c8afce198e1ef899f9c79742d323df398108b2725be722f30ae782b147b7a1ddf0f1e82ef47de71ddb0fed8dbce15161d8b061d875ec2f762dec9179cb34c177a1e3d0b4c8d00c3bbd38f38f648219c18ce1dfb0bfd85e1c3e0e098711de829c42f620cb5066282b142f5e172f0ae78c1cc2dd217550fd48c9cc15160c3b14368d1cc4ba532738a8d8d1cc3c6a1e9512394d1ce19ca24738fb78797450e7080905644c1ce2d921ec91ad98a1b42c76158b0515874a410d21fa90f2e8b6ce10320cc89ad9c5b243d92291d0add82a2c105625d30e9485d9410d21fef0fd48797419120cc89e59c25242bd217bc9a59c300413f21ef90b6c85ae4128120b38e9485e4413012f33860082444102209409d99c57743ad12b338bed87f6c2b161d8b0bd585eec11f214f90f098584c2a863e338581823f25c67179d0aee87ef24c670cbd05968b2b4187932338fc882602446709dd1e19c24f410e52c3385658af4a686708010b64830ec2c76093b05458562c2f16174b051582e2c57a70cb1055887e4418a23dac96e9c318c10e535d3968e8974e10020c8b061d875ec5bda0bbb0ac585eac29f208f90f2c8256413021539047e4b34e3bb61fdb05458762c18761d7b0bdd8fd4e50da2dec97a9c2cb42dba27538bce87ef276a70c010f64875b416da176d0eef82b7c524623bd1c2985cbc2da20cc51ede85f842c22333d04a0821c42bf6) (ReplayFast.packedGroup 6 0x941066382b1c6cbe1f5104038281c2b060887064b8a4ba49bf087d1bb88200c13f229d10bf34fd7e3bb615bb05de832b414253b5f8ed185e8c10c6365f04fc87be46ee208390f5c82ebc3f0617ef0ea285554593d365f860087d1c118e0cc70efd85fec100e15fb05e38221c12821f51066c8fcba40bf0a13067187d8c10e63acf047e8ae7e2c060bf299cfc300410fa0ab31f0f825042bf61dfb0fa38545c2e2e09f90f7c8ddc411b20ad90ae18cb243e661e7305294b27e11fa3a1d051d858ec3d16158b05b5831ac5e3f15f906224dc7e10d61d6b0ebd857e410e6231f8571831127a3f1ddb05ed82a2c3d160c3b062d823f42f460a2c9f0fc7b2415661f51066c827e4118e241f0bfd87c54152a0bc70f824907e18021f470663877ec100e15fb0bc38221c695d27ef92d0830ec15161ddb10d548fbe3d6a08b29ef7c7a142b060cb29af7c2d9c19ce15ed064e4a7be2ff60ae698f7cfeb417b521ef84a08fbbe2bf62eef8ffd8581c3bf608070f0385c5c132e0c1714774b3be4b42085d1277c30ec75d21fbc9477c21f4156632c91c0482b4c11a60cb31db7c200c56df1f930a794cdbe2d92322f17c7875ec16f6177b0fbd823ec15161e8b0ac58762c2f16174b04958216c2b761d4b05b58262c2c760a6b0f158284c50da1d2905018298c11fa15f90fc18590c745e240f051087f44765d35af843e82acc19ce17e70b4b85a7410063809046982b6429e609f90fc982b1c19662caf85038325a695f094111de87d44176128af9e8e82502615f094104ec8200a7e5f1e850f9a82ec26e5f17e7040149cbe3bf617169d97ce0bc2a9e212f0b0a874443d5e0a0f04db8555c7c5d292f85d88c4be3d6a0cb29097c23142f9d3e2f855782ebc10de169918444e8be100215d11f674c8be3bb61fdb05458762c3af617bb10334e0be1002217712a7857443ba222cf0b1e82ab4759e2f8f0ebd85dec11f60a8b0ac585e2c2e96085b04c5878ac7d9f09811913820b43e820ab09d67c5b243bba0bdd159d48b3e2d920bbd05ee874a410560c2b051582a2c3d16158b059d856ec2ab6163b05098968414061ecd0a918290c2b59254f954787b745f1d294f9b278290c789e15ad15b3830aa6c9f08fd0a91828ec3ba61e8b0f7d8742a789f0a43062189fdc3a161d5b0ec5827ea609f095b061d8ca9c2b592f8f8b6482ef43f7a163d0f1e82ab410e608630509856ec3b760a8b0f45820ac18b61cfb0e9487f344d1f17951d47c5fb417e52a8f8b64875ec16f6177b0fbd823ec15161e8b0ac58762c2f16092b042d856ec3a960b6b0aad8262c2c760a6b0f158284c14060a63047e857e42c860a4313fb82ef43c7a0aad0e948903c3fa217ae9e07ceb3410592c0f8fea857542f49240f84008260418621e510622820b42baa1ec10eb449fde2d920bdd0f66874a417d215ac9efbc7f0c144608fd061d828ec2c760a8b0f458562c3bb615bb0aad85dec79ee0ce30ef18ceda79ef0a130431821cc2c7a0bbd0f6685ef4161a15ac9fbbc20042ba2322704c082d8415612b7785a6856b266ef08010558875a410920b4104f0495de13ba08729cbbc27cc10e529778f768cb1a62ef32170509485de2dc617ae9f3bcb0dc3ec60ce30ef18cedc54ef36b70f6e889de177a1e3d0656828b410b60c5b0b2d82a2c3d161d8b0415875ec2e760afb1753821ca676f0a23047e830ec2c760a8b0ac58216c2ef608730eee87ef42e1a2d369b5bc5b246e6e0c3b0b1d82a2c2b16085b059d853ec2ef608730eee82ef43f7a33670f348d89a6e6f08fd0f018580c4a6e0a8b042d87b745a6f0bbd065687f324a6f16c90415875ec10e61ddd05de878f4195a1d290fe6879a42cb60bf31e1bc762c15f52c378b648e55c74ce2fa70f348254412d2163d10eb821cc10c60a130add876ec15161e8b061d873ec17e61603047e87f0c69ad21d78ebd82dec2ef60a8b0f458562c2b76155b0b1d8284c2b9a30269a6bc218c142615bb0edd82eec15161e8b0ac5821ac3ad60c3b0e7d87cec2bf225a105f98580c5d2e15229cabc5b244d2e0a8b0add8284c14060a6304318ce5c10e6163d05de82f743d9a17ad0aad8756c3d161d8b0615828ec13f61d29047e82354572f0c430e854ce5e16f6177b0fbd87a2c2b161d8b05b5858ec14d608fd0afc8ba5e2c860a450bd749a5e2d92082b0b958326c12b60c3b0ebd8c85c14261dbb0f45854ac18b62d17043987774177a1fbd0b16878f43a5217951d664b45e100216c90b1e85ef4177a1fad058682f7414861d29046a87fa4114217f4990bc280c10c608fd04398290c2c7a1fac9c0bc20043f860a23047e830ec12760a8b0bc585d2c171608b10658875045bcf0a6104c04d79e3ec60ce30ef1823f410e61e030eee858b25dcf082b0ebd874a410e61e3d0eee82ef245cf0801062585d2c10b60cb104f08548466ce0bbd0eee8273410e61dad05bd8ad9e3d16155a99b3c5b243c7a0cad0e94828ac3c56158b0bc5858ec11f608fd04398780c3bba1fcc9d33c5b245f4e163d0f1e874a410561e2b054585e2c2b7608fb1033c284c7f4f086304394be9e177a17cd04e68284c2f5a33a79543856ea474f1d7b0bbd82a2c2b16174b04c58e06c196131a785ca85412434f1d291f53c23543a152ea78b64874a46d8e17951b1387ef2654f0a43047e48a9e2bba1d289e53c20042d920c8b04158766c12b61d7b04c082d347b8e15210ed6876ec175a163d0f1e87a2c3ec636c70439874a439f608fd0bca8f89e17462e278ac982fca6c4f1de305f985f4c2c0615229913c20042d9215d10ee8882ca684f0ce304d6821cc2fba0bbc9813c2eb414260a430501823f26f8f174b056582a2c2f161d7b0fdd8f71e2c261e130fb18338c7ab539c78f64832642ed20ac890e3c5b243f7a16690aa44db1e2d92082b0ebd8f20c3a5132c785888d4ec17221e151fa34d31e149a154d0f7a82f0c2c263c6d0add4fd1e7c8e241d0415828ac3c5616d105458562c2f16172f0add858ec11f62ded1cb582f0c67e53e4793438776c3fb6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8732890879a4ed817d918b6487b248b220a130add82a2c10566190a2c8c5b243d9208630439823ec2f161e2b30c8c74a410d21fa90600824c443dd4e91860091c44659209f90f7c833643d420940b548c5b2414c60a130add82a2c10561d7b0e948be3c12a22696ba48d8684d0c217ceb248c5f9c92821dfb044585c5c116548918acb8781c148d50918600821f42f321f990f8785e3c109e1e4f057c858548e231f47374082b1ab62308010b648c1fc2b3a5e1105458322c10561d7b043987774177a2f8f0f1e89a5c3a521e690f289bb04130208fd051087e0c4bbe24deaf08c5b24167615bb05098280c10c608fd043987e0c148608fb211085e2c147a1e3d0f159a1843a5208690f6482abc175e1fa911de887fc2b12344905b3857b46b5d601185568cdba802308010b648338c3ec61de337708776c17b61fdb054587a2c3b160c8b041585cac18761d7b062d873ec199617bb047e821cc6bce1ddd04288c89c14a2520104c0832c43a5233670aea878843fd16ee1ba70823f43c06160338b082a2c2e96085b0add90e043bba0bdd1d67821cc3ba208b111d38214445cd74e1861d828ec2c760a8b0f458562c3e560a9b0aad828ac2ef64cc12cc09d602bec37e610b718338c3ec61de335b0826ba8ec31e351c048255413696b61acb0830ec2c760a8b0ac58216c3bb614fb0bbd821cc3bba0bbd169b87ef44d1e3366acb0ca1b42a9d696184019258670125440b8b0c75ec4a6e08730eee889dafcc34aa13e308776c3fb6322f05458762c10d60c3b0bdd857e450da0a130aa78280c3eaa2e08be30c5b24c342286d0aa79a18413921e3d04188e99cc0820bbcb430c5b24459e163d1d679ce841516082b0435875ac3af61d290afc8be3c10e6179505229bb042c8608fcb9d0c216c2b76438105018218c11fa08730b2182dec3ef61e8b0ec582dac2ab60a6b3110857e4155a0a44b0d0c30ec1476163b054587a2c2b1615bb0f9582a6c2ab60a2b0bbd9aa86a2420a12a550c20042d921ec904d782b3c19be1d1f14368588c477a0c3b051d858ec12760a8b0f458562c2f161ddb045d856ec8d8275c105b582a6c2ab60a2b063585e6c17160a1305de856742bf20b4d0b31828f43c7a4b010e79874a43fa2086904c087ea42a824b412960877ec2b122904a890c200410c608730b1e8b45c177a27f7052197d02ac43087d0b838221c3bf608070bf385a5c112e33b4a910c7d441281622199b796402844316c905de88b3c2f7a5f810f66877a42b5a294f0aad9900410e568218a8c85f54106a241d0415830ac14561e2b054587a2c2b16178b0add853ec3df6163b047d8a1b4159e205f043185e8c3bc60873047e858f4572d75c18eed91b043f7965c1935d917065a76234abce0c300410fa3d410aa68253410061cf5048682502fd831f472f60c77ec19cd6ec185018580ced830a1305f99e6043b7546c1845d856ec14260a0323a052b0615a60802b960c5834100552c1860092d045dde0940be60cb2bc3b4d5cc18aee82ef2d9830c69058e53306918216c8ba60c53cc70121f530459513061802087d04868270c559148c18ee88d09c3a5150c18ae88c89c66ed40c18bd6856b4be8317210bfa5bd063bf61696a7a0cfddc702d77418b49832caae830a230fe1823f28e8309f30b315ed0650da25551c2d5ad063dda33f2a5a0c3004156615fb067385a5c128214f30f068562411a6099caaa0c7d1c158e1dfb050385a5c192e6e40a4a0c2acc2fce08170efd8201c2e2e09973720ce02429e608d3045955906110e64411def8201c13722bf2b520c21f42f0e08473300877ec100e1f47040b827e43df20ad91db05510615a608b2b220c21f42e0e08870efd8201c2fce0cc732808200ac0831ddd134b8c9e4bf030a1311678280c3d9a08fd18138310c2ab61d5b0f458762c16f609fb1f53821ca87033f5f050987f343ec61e03047e5d606177a1ddd04398338c5a2d79818f45873eab303174b042d8776c11620a511d3387d8c3bc63366af40c5fd43b596e818efd8281c2d2e0c971c6459a06100216c90b8c832c411621d4137809fc047b8e1e130b09875ec2ef61f6305458562c11fa1e4b046d87d6c2a061d0305a8825a418d2408184f682c72fe0315bb05458f29ade0316c917d08bab414a215bb1d3382a2c19c62ee6b580c20743ad14b01be8082002e60317bd0b1e878f4d20143018af682a72fa0316e3052282eb42e860ca10bfa55406a2021e86b280c2b6413f14501845087fa2f20336d10b3156406604e1612b480c56ecf0020a8b1b63544063bf61e26b080c968412660c351ee3578063a521e3d0bde53806477a3dd8bb00c7bb414e1560191de8a582cc030c010bc38211c3bf608070fa387fec515d520185d18ae7c3c2542018add9e00415161ddd2600c75ec10e57401920e85ef2a80317a312ff590063d160b7aa200c7b143f8978018add85eec15161d8b041587f6c483a1fbca000c75143bb6322f054587d5410d61d6b0afc8591247ff1eb511de82ccc6bff272f0bc3497fe14461e129cffc58f43a161d430fd6487fe18021ec9043e82acc4cfe1f13044982a4c3ae60b7304fe8f87c483e09410f7c857ec17f61ffb0efd85fec100e17170ba38249c108e0b3311de82cd417620cd1173f87ea262ff1635120e8e1fc2c252e7f8bdc8d9fe3b121e64933fcd6fc2cba339e953fc75b42eda1fb1063885b443a3e23bc923fc2a2c2b95387f993c820aa50ff3ae90bde4c1fe645e207f8bde87ef43c7a3ace9bdfc58d4483a0a130b09828ac1406158b0b1d823f26b7f0c010f6482acc12ba08dd056e823cc3fae1d8f0f8f8317c2c7e3b3f0fa38231c3bf617fb0afd87b1c178e09410fa88336417621f35139fc2fe43e093b3f8600821f413f21ef91bb88336410721eb90f618770c175e09410bf7875142aaa0bfb0bfd8259c2ada15df05b685b8c4fbe16d1066f8ed7c142615bb0545821ac3ad62f1e93efc5a6417613bdf860085c1c110e1dfb0403857ec198e28ae92efc300410fa14fd056c8ae0413f2) (ReplayFast.packedGroup 6 0x2d37050959da63dba0bbd051e858f43c7a79690bb28243cc6d309890f69955a43bf61e870b8b88fbc7171556985b38339c2bda169cbcb4c5b24c0d208730ebd82dec11f60a8b0f4585e2c1896174b0495876ac10b609cb05f5829ec3c560b7905848554c3a5216e105d282944121e08b104c482ab4105a3c0f0b3a826542c1e506906049c1a6490a08c8a834d1ea4180160698b648218ceb5273a90bca874a418561e8b05b593f228f5309411695878343bf61ea70f265cea63c6a1d1b0b8d87a2c3b160c5b0e7d85eec895175a98aea9c6a41516085b0a7d8fd7cd3530bf324d4c5fb43f9971a98eb5875ec915216e317c782912bd5316c90f6e87674177a15230b1e878f41676173b0f9d82a2c3d16158b0415875ec18b61cfb05dd874a410e608630bca912a614260bf30bf68b4dad1531ed32388522a63d961deb0b0d831ec1612206d066a57ca618021e110ff082502ee531f170bfd8589ace5308012824983249792792923a487a64133215990ecc82e6410ae1f3705878223c3b1e1f8f052794f22f25308010b64877543faa602910c697e245f421ee50bb2856ec3b760a8b0f45874ec18f61d7b0a958316c39f65d0904398218c3bba0bbd05f9878f43aa61d293e8482604b05215393044560a62b2617ed047e8b4dc2bea1f42b014c20042b321d993464875ac9f933a1106075df263d0e0b870efd8781c2d2e0a971c0485cca9793082b202497322a79316c90bbc82fdc899208630eee8784c177a15bb0edd878f415161e8b0415854ac13d61cfb0e9485e5417e631d10ffb823142c2a66c8ab64c2ab4145966c98b649ac0415460c690b8887f14d482160f11de82364534209f8ae64c20ac3c560a8b0bc5856ec11f65e08a264d742410e61d7b3464c2a2c2b7616132864c5b8c181d60c98ed585eac1516158b0ebd82eec2c261e1306718fe9a8e9308010b6488634bf122fa10add876ec17760a8b0f458562c1056172b04ad85bec2a5616ab0e7d85eaca89208fd0fb1949243a520bdd05de858f48a1208630bca82fccfa1209810a9c85de4d6021d9304a887d62a4931e3d05de877748a1208d536848742c16863958aa24c5b242f46584922f8874a2b0930bdd05de858f484124508a824c30ec9212404985458218c4fe15f89840085b24ba1245090431877743c260bbd0add876ec177617bb0f1e82a2c3d16158b0ec587e2c1056161b061d874ec18f6152b062d873ec2c961feb0b8d874a42f2a0bf33e8482604911260890fb1857d4e51215d30fa185ce43e720cd4b944de2243e721f430f5288eec3b3a17ed358087f3414a20aad0ef082a82f1131d53066a85ce43e8548898f1a87f4c811260898ac9823f281131f630afa85fb42c5a1fcd052882ab4a6121f430ea987d94154a0aa10ece87782a6131f3911dd8764c2bc97d098f289ac02ba13163d3cf85b426100217d1228087eb2aa1317bd0b1e881fa8a13490904398be8464f21d7aa484c30ec2c760a8b0ac5856ec2ef65e098b099b82619c60872a704c200429f2177904909182611c20980bd04c200429f208f90a9c824e4130215590637508262d921ddd05de878f43a5217951713550265a7614f8b204c5b2417863df721f88a1b410460c3b0b1d82a2c2b16085b0a7d85decc3420ce30ef1881fc10e61ddd05de8fd7c5a6e33670516879a4751d43f1bc788338c3ec61de3153b537c618021ec905b885dc4119145f18f1e9e7c63dba0bbcacf8c7a542a0969f1843e87d1c8e221dfb05698dcba83e3087d0afd8581c65921dfb0f0387d1c182e1ef93d78c570c10055af1843e85e1c108e0a470efd8201c3c0e1717040b8565cd2c14cf1847e8548c18760a8b059d513c62e7a1fa8bc78c5b243dba0bbd0fde828f42c7a1e3d0ace9aa44c34260113468823f43f0616432b9893cc42b9e1657055b8333c179e17f704a78273c3e9e0cc53ad8874a410d20b11060087b24a3625a71049887a842d42154f0fd487914ee621f8704aa82d3c2ff617e50f698249c2ac95a718f64821f4ef6208033638877ec2f0e0b470f139cec2d8e31e870f5385c5c3c2a0c011f778250415ea1e4d0aa6856c4199222db044e8291c11661e070acb8e022ef631ec90ff38205c2ff608070ba38249c108e73b18fd4828641032154f0edc9dcc4169e17e5130e5d6c610560c2b0f1582a2c3d16178b0add8556c11f63176a8d8d52c43c2a0c01043e97d847dde178704238291c12821dfb04038781c3ea217070ee385c5c102e159705d88200c70121f350eec8f7baa963087d0f0687854bec2178704238291c3bf608070f0387a9c2e2e08170acb8aa129e630ac52a985dcc62aaa1e44ab98c75ac16d6176b0fb5823ac15161e8b0ac58762c2f1615bb061582dec2d360cab05ad9aa82aa6316150b888f9dcd262686104375a4c63d920ab32ee883374186e1cf70bc78597c3d520b2f352095904b62242312a1882b4c2c1a0c9d059885b9c100e0b06a118c30043d421e0d0b5087be4fd820a9caa18c300410fa3771126f827e4570208c7056385b1c128217fb05038781c3ea20af505e38761c192e0ba70f26855342b620cc9044e822cc3e6608b50ac187a12bba30c01043e82accd5a21799042c8203c3e1e509104fc8234c3e8e08c70563877ec2ff60a070b4b82f1c192e14f31c0487954196617f304425ab463d920ab339a887c54152a0ad7053b8247c145e6a412b2096c443da260d10fc1823f4d1a30a030b018284c64f25790b068c3004f6a21ea10f0685a843df21f470efd82d9c19ce4300bda8c30046ee26e5115c094882e6a30c01043e9d244fca21fb5043a829d43f0215fd0f2687a9c174e1dfb0f0382d1c19ce16c7064e87be43da617b8bf28dd944d0c21556b728c27e45f961f04bb28d9944d0c209b6b328da904ac826a512d8856946100e0cc6b528c300415661ed127489f6442b020cd904fc87d1c158e1dfb050385a5c192e3809065985a4caf220a8b0add8284c140608fd0fc18937c3f2677918469853caaf2316c9041585cac1936095b0ebd89a5c3a52)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69793512c302412814a2585de87ef4147a159d04198fbbc5e666369040f85d942a461f3b0ac582eecb04b0a133412c5b8c3f5d4825840085b244fde52450ace99d14d9f24dc5139097ba42ce21e7104b8855c43ae20b970b9b821dc3cee08f7057b827dc7dde2f332ce2537163bb61fdb05458762c187617bb3c7c56716177a0a3d0b1e90b142cea17ed28349eb1414261f632678833942eca15b72c0282edaf58b15bb0edd82a2c3d161d7b0e7d82fcc10e542c58b1687f34aed22d371faf82ab43b760bbb05458875c3d16158b0ef5830ec10e60cdb0ff58a1b411fa0b1d06218590c3b265cb8b3a2c20042d9216230f018580cd28a1e710eb8878a4163a08db066d82b6c15161e8b0ac5875ec17b61dbb052d97da2d28b7e450fe68316c3d160bdb139090fc2fc8b1d4d1faf9902415160bdb0fed875ec3d161d8b0e7d85eec948b0bf33922db824142552458b6487ef43bb60bdb0fed82a2c3d161d8b061d875ec19b61cfb0bdd8a1b414260ce30fb1933c43c06160329008787416ba0872bbc2c20042d920915058a85c543eae0cd70fdb831dc2e1e0a1f0b0f87c7c193e169f0f4f82f241852510504c0828843cba5a850f2d9b3e42f160c030b118780c1206156b0ba7854143e220c2f0462907c4d1f15a85ba42858b43f9a3f5f0545830ec50da25a10ba787c447dde6e04ba42c780ce60a16cd13f79c2142af247f90f8885d3ae10b68052678823f43af20c3b05458792c2e96166b0eed856ec2a0a0bbd050985544135a0cb0b982c28b47ebe0a8b061d8a1b411fa174f0fc187d8c3e220a130edd87a2c3cd60b0506178ddc4dbd15105864582e2c1516178b042d94812dc0b080135fc8780c2d9a6cf921028260419160b8b054585e2ca40b15bb049d90e02840b0c010510825048ff268052678833942eca0a6f05779601618126978b402c7d8c2bea0a130add876ec15161e8b04ad8252c3cd60bad0a82857442aa147f9852c855e4dbd2174eb5fcc2004d1f26cf90fe68fd7c15160c8b0ef5830ec1302286d047e85d3c3ec60c430b218284c3b7617bb0fdd87a2c3b16178b04a5879ac3fb60acb05de82ab4b5f20a5936f456be6100215053bbc855448e220cb10f69878843f4a0aeeb67cc216c18b60a8b0f45830ec3b7678f9847e87d8c142568f986018588c120669f10ba79dde418b61e8b0edd93de644a20a12bbbcc200418021fcd1faf82a2c1916082b0eb5826041442094132bc82f6c3d161e6b0a8288804118a3d1cb2bcc2ef45a6e0aad0b22832bad2f309893834525e6100216c90f09856ec3b760bbb0bdd87eec15161e8b0ac58762c2f160c8b0415826ac10d61d6b0ef58586c12b6175b061d874ec18f61d7b04a585b2c2a5616ab0f35827ac18b60cdb0a9d821ec39f6164b0bd587fac2e361fdb056589c84177a1fbd051e858f43c7a159d2c0c90564d9b261d9391c875943baa1fd5365c82c542e2a1fb70b4f82f24130208fd04f682e7416ea15530b1687f34155a7ab9058e8320c178a17f0bd5cc20043e060b930a8285544196209211c2d87884b9731fa50af25b2e6b172162d05ba87fb411fa1d693c5cc7bdc664158b9840085b248e726f390f38875c43dee0b1d3044821cade7316c93394874a42a260b13366051ce610020c0105ba87fb411fa09130a9b87bdc2bee164f04cf82d7c2c7e093f04c08e27414421f2f066282c442d3238b11f608fbbc12824639040f82d942eca08ef0ee785764dbd1463984c48e2e43da61e870efd955a2e4735cd92f6c82e44b87142398b108548417595c39840085b24907208732f74823f43ce21d7105ba8564c163948398400830042d9209130a8982c4c2e2615370f7b857dc2c9e099f05af858fc127e332104c0879a412a20c690f0a82884184a1f2f058e823bc1622169906628a3442cea3ec11f77825042bb22298b0ecc20043b6a17b50fe657b6610020a2d0b1685ed4155a0cad05ba87fb411fa1ef71990875a42baa1d950afc859143f5d5cd9ac6c85b22d9b308010b64878042a021541206c92364b1b315150e8a878d291b316c90e94879442eea162ca06cc20042d921d650fea9ed643a521e510eb487b042c597b5984008245419ae0c770b878587c3e3e169f0f4f823f43eea162d06608214419061693058885a645e9a0ad30e918b4ac4e5e1f32a0acc20042d92097d0abe87e0c18fa1f6323cc828043c02672904f6854543a2a171504d9878d4ef3208ad055685914e0b21f43342c822e43dca0ce53fcc5a166100208e5202c5c16610020bd30ea99016616ca7f998bba85e4cdf33162d046082c72ef3308010fe682b0414594799840085b24fb3245090e8a85c543f6e09811338832bafb3308010b64826cc39e667290f38855c43ae21737043b879dc11ee0af704fb82c042b926d19041c85d0cb1321fd505f987f4c2fda1d930b1687f34155a6299043c85d62c53374990b1c859e43bf20cb10a8285542e93309e10af2832c4167223ed0aa85626610fa0ab3348c856dc102a6319238c832dc3e220aa324a08200c3db255410b7c51c66f3d214f90f1a85b843de655e932f482c72c63317590fac9e7a4ba330b950f1a5b466cc327119348c85d643eb208f90b7085944abd169198ec985654184971198fea82fcc3fa617c50bac85fb42eca1fcd0ea9822b43e856619bc0c877543faa0bf30fe985fb42c5a1fcd045682ab43e861e450ea9877e42eca150504f0832c42aa178198bbc94062b03308010b64832442d220a2ca80cc20042d92087d0b38879c4172e1737043b879dc11ee0af704fb832dcd3d216150f8882a8c928215b7040187b64dbd30ac50b4c88424695955e9ab64822c2cbd316cd0f9882eb2f3d309390b1c83352d3d315950fe2527a6142657690b718216c19720a8b04d557ba6100255090ace99ca4178664090f4c826642b321d9905cc8215c3e6e0b0f04478763c3f1e0a4f048085c043cfa1d7d11dd82e743c2a50e8b474c7744196148e99c049bd043d0d50e99f7797aa412462f3333b457da6177a163d04398218caed3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b0bed85ef43f7a1e3d05ee874a2cd1b1edd328651a36146e0af7064f8797c127e608cb946c7f5c11ee0c5f2f7450a36142633a70ad6572364bd61ec8b646c30ec2c760a8b0ac5856ec2ef67244bc46c59c412ee5ee8b446c2acc152e15973a605423610a20ab0b046d8c34bdd1408d97998581c619a3eeeb786c7a1c170e49410efd8781c10061697054b92582d61b1e590aac87e52e61b0b652986c7a543c69630d8eed87f6c15161d8b0ebd85eece489750d84d282edaaa1b1f950f1a59436f5ea490d05be85df43c6e6a0ca486db834c3b20c5b0f45876ec142616e30b575b836ec1a179720fa5d836100216c9350683244b03265f5367c5a836a01a7c0d0f09950049fea1fc315385f0362f761d8b0fed9d7d2981b3941043e5d036156617e7040b877ec100e171704cb8e024abea14f2a806c2ecc2f661ef72c1287674f0016ff58afd825029feb085b0eed95da42e1a1fbca3fac5b242b7617bb05458762c10561fdb193658fd63c720a39066a5f7d63b3a1e750fde8c7bc2c5975f58ece87ef2abeb08d30b99597d6a80209750edd8feb42c5969f5a8fa93714bdd171f5b1d2828b2a3eb0a23175697ba283eb0b370e878563c189e4ef5af7487f6c3b1617bb28648284af5eb0801353a87a04133215990bcb82cdc3a1e0b0f0ac78763c3f1e0c4f0527824042e021e7d0ebe97ba43bb60bdb0bed87f6c15161e8b0ac58762c2eb61d7b0b658336c39f6164b0bd587cec2f761e13050982f0c19c608730f0a925d42a461e9305ce82fcc2f2a15950bf89a5d613da151ca4bac7974f4ea1fd50bb282fcc121e169333da85a64162238b8ab3ac5b24139268e90aa85e9d616f217310b705a9d692f20bc329b287854e9aa0b7d04898544c3a26171305d985ecc3c6e15370f7b857dc2c9e099f05af858fc127e0a7d04be957543cba73b51f778bccaaf6b1d550f1a59ed63d0e0b870efd8781c2d2e0a9718845ced6100216c9245a8216c18b60a5b0b2d8796c15161e8b0ac58762c2f160c8b0415821ac3bd60bab05ed876ec3d5615eb056d82cac2ad60bbd0509828f43c7a6ea50b71874a42a821df931b49b35413024ad5040f878e42b4a0ba50aea878843ad20b790ef887d62916b4e253d9a5c2d63d9216e90b4c95cd4103e69791c5c87fc4534a1e86ab9ac78e4b9a967358b2c967c28e6b385b06585ecd6100216c905de87ef4147a1e3d375285504c6d2081f251a9a094142615bb0edd82eec15161e8b0ac58322c10561deb0b55827ac2f5609810e94878e42b4a0ba50aea8788416f21f590ef883092946b080131ea8cc8410560c2b051582a2c3d16158b0f75856ec7ebe0beb04c58284caed20a2d04c085b8c2cea1fed05c8878e42b4a0ba50b4c857542c122d6d06128332414b208ef04c3830245e4163d58eca82544145a162d065687fb4713a0a12aaeadcb542a460b3b0b9d87cec3cba0a8b0f458562c1916082b04f58316c19b617db05dd82ef414261e3d06569de64145a4ad585c8920e2e5ab21ab0bed8562c3cf67cd585ce858cab9ab1d550ad25b3563b2a095105825d356e6aa17c30f118308cd1aa4dc510d55a35610021db50b6b859dc143e085f30ec8216c18b60a8b0f4582f6c3b760bbd0fde8284c2c7a17d338b05cd5610020c0129f289c84177a1fbd051e858f43c7a159d224a8588c10467d950ada85b5c13ae167704bb8323c143e1e1f062f8797c3abe15010f809876410b6165b1f7782a2c3b162f330ebd8d00416560afb043985e5417e61693040e8764c3ad21e6f04a8858bc10aa169927ca8b4ac12825f958efd87a2452094f95860485764114a0ac923cacb8ac2c4d7b958f5385c5c2b2e1e4d1c04822741165639584038221a872b423904005f656100216c914369b3e45eaa0c3b051d858ecb0320a8b0f458562c2a3615bb0a7d829ec2ef65cd92bb48554cc81208730bf6859c412e2157105cb85cdc10ee1e77047b82bdc13ee0bf31f77857545e661da531b482eda892b7715358a973643a36171b0f458762c18b617bb050995da43ec61e0326785dc562cfa157d30ec8548c18b61e8b0b9d5ac56862a63152f7487c4414ad63158f88832da862b08010b64908542ce21e7104b8855c43ae20a290f3b823dc13ee636905db9d8543ec60c430b218284c174a4e159ca8856eaec2b4cf10f018580cce8a0b1d0aea8236c15161deb063d8554c3b494215840097ba43b2e1ed70feb824dc3a025819042d8316c2cb66cf9054587a2c3b160c7d0f0198da43d961deb063d875ec3b760afb0aa982d5c1612087324f48b03ca40153e58eed82f6c2fb61fdb041d82a2c3d16158b0ec585e2c3d96082b0b95826ac19d61deb063d875ec12960c5b0e7d8592c199617bb0f8d96064c3b20a132e6c937142dc60ce30fb18588c3c061fcd0b16875342d5a0cad0439948042baa17950aca82e54beca08010aa89004419620b0104f057d96100216c905008780419721d290b6292d943fd15b6585d38781c2d8d4b658aa9856942e1153658400875943baa1fd53952828042c021e010a8085504874a52650fba8588c2c0669450ba78245419ae0c770b878587c3e3e0c9f0f4f87c443cba0c011f7782504158a16991908549962d924dc5367c89c84177a1fbd32049de64147a1e3d0ace82454162a0cd7063b85c3c2c3e1f1f064f87a7c7ebe3eef05458bccc3d961deb061d82c2411fa0c430b2187e94c6d20aeeb1d2cfeb43b7543a584008244c2a260b130a9b857dc2c9e099f05af858fc127e1e5d0bba9ba94177a0bdb0f458316c19b66f98b752c3004147a3eef16958bccc12821dfb0f4487a1c954b169906645ca96ef0a47250ada8275c12ee0c8f0f0f8317c3cbe1d5f0b3e855f4c3b20c5b0f4582f6c2e760bbd0fde828f42b3a08330a918fbbc2eca2f3331b487bba8e4b16c92292824a43c6e5819042d8316c2cb66cf9054587a2c3b1616030ebd876ec15f64a44a292d2094122615370afb8593c133e0b5f0b1f824fc14fa097d2512938963fb61d8b0bdd96092cc4b081f2312c30047dde) (ReplayFast.packedGroup 6 0x9890f69955a43bf65fbd8f439bef616220cc8a7dec56943b4a1e39058459ef6118a08d90f8882a8c13f26ea534f88314c9f2963bda62687ea2877b1d1b0b8d976f63d161d8b065d85eec2cc61e12b2ded4af43fb545bd8bce85ef2f37b1dfb0f63566f63d361ddb0646877343f7951bd8f9082602c37b080105558216c3bb615bb335e53af610560a8b0add922f2cd7b0bbd0b0987d64195a09c1041652af63c6a171b295ec762c2f7648bca15ec589c5c561f48ae5ec200414021775058e853c4161269790ed28207ab17b1d0d3e6a8548a917b68250b095c2f6455a0800a85ed41b4123215190e8c82c642e3217d5041a828d4c27a1e130add82a2c1056533d0f1b9e2e2a67b0801369e8220419020a37256e5b4f6ca7a0b370e878563c4839653d84009c4f42cee0a1f0a8087c046801713da36e8327c95b9613d8b64988f4122a0b150b8a87d5c19ae0c770e8785c3c143e161f0f8f8327c2d3e1e9f332e588f6100263dd04cc876642f2e0b370ac78313c1202241d0415878ac1516178b0f25859ac10b61ddb0add853ec11f6150505098554419c608731d6782fcc145a162d065685fb42b7963dd8400947742dae1677042f8557c2a021f011a0082a2c10b615bb30ec8284c19c63acea8eedfb74146e1e37256e5fb768dba1ef71990820ac151615bb2c1259b76690a081ea36ed2b7415ee1fdf35765ab761516082aa56edf374126e09f70f4f828fcd5d97cdd8b649d174122a0b150b8a87d5c19ae0c770b878587c3e3e665d0f09856ec3b760bbb054587a2c2b160c3b04a5879ac18b617ab0f0a8743416220a5d31ae8748c5e99635da72e820043a1a2f4d28ae87e0c2e9e08fd18fc87b7416ea162d0aa883304e2bb1d410a7c54576158a35e11ad88f144695a154113d85397618020a1105f0887baccbb0bc30f0a9c97418760a8b0add93de2e4bb286d2ba085d3c3a220ac5108487be4107237c8ba2ec5b24efda159d04de87af4f33a175d0beb87ddcff3a0a130b71876baff3b15bb0edd82a2c3d16086b04ad830ec12961e6b062d9de64145a1fcd1a0085544cb3a1df90a828220c11fa1f630afa90a32cb3b16e30fe885eb2f33b08010b649c4743c2622792824983242b761dbb05dd82a2c3d16158b0ebd85bec12960c5b0e7d8592cb0326aed0b38825c42ae20b970b9b821dc3cee08f70f0082c043c2a531d04398338c3a161d9d0b7082c448e3a0cb7056282a8c42121ef9041c89124ea19471d8a7c823e4168608fd04ac8220cdf99531d8e7982fcc2d266d1d2e8edd0347d816d1d860099ed43b2615b705888fbbcf23b0ac9066483024923b1e8904a05c476100216c905e19ffb4d5da167104b8855c4172e1737043b879dc11ee621d0b5987854a439721d8545853eaa43b0b112cb658876d91a286d065b878543a220ac5108487be41072244905db826943bd60beb054587a2c2b760b7b39225ffb6100216c9054885a44f3d977eda5f696fb4d5da08d70feb9f7b2b7db0877047b9f7b297db16c90aae875742eba7b2d0ade5f7b6100216c93d7682a442d225eed0f0987b74f3db5819042d8596cd9f20a8b0ec58580c9e9a0afb05f957bb62b761dbb054587a2c9e9a0c5b0eee96062f5db6aed0f0a913b2d5db16c90e94820ac14561e2b25e482a2c2b16178b0add853ec2c7608fb102f513b6100216c90b38879c412e2157105cb85cdc3cee0b110f2e87b74ccda0bc322b698c34d91a15bd1436828f42c7a0cb7043982b1416f663691ad887a2c176e1ef905f5820e41349456d8b59965b2f2db0cdb0a8e565b692da348505db525b6c2da0a130b7187adac2db15bb3d6282a2c2c061deb061d823f418861da4b336c30043c262ead0edd856f43d16163d04f591424f58a1cf30b499d0347d823eef33da82b24199269190f449a8942b6d486d850882f841281506d840085b24cd1a614d2cd682a042d021e7104b8858a43c5275ad0fea85e743dba1fbd05ed93714c61a2ead0f458580c39f60bf2bad6c7b742f3a65ad8f24916b63f7a79ad995682f2ab35b08010b64982b43b920bc90be482f74e55a1e81277a5bab62c9215490fb287c22ad5b0ab30b4b9de44aad17aad8eb2830542c1e0af10fe25cab6be5a5ee93e5682f0c5d597cadaf749a7d49b8a630d17568780c2c0616230bca9a512b15b1fa92448853ca915b0c010b0885f84128160adb7968287c10be5f2daaa69d632de5b16c93196855742eba158f13909ecb65d5a0bdb26e287a2c3c060c5b0fe658cb6100216c92ae6826642b321d990bcb8743c12021e7d0ebe97ba43bb60bdb0bed87f6c1076630d054587a2c2b161d8b0bc585acc3bba082b0b9585d6c12961e6b062d8336c39f60bcb0bd587cec199617bb0f8d8c8bc3a5231a70f09878f49f9a09d30a919ff34acea7df4a016c7d94e6997fcd857082234df9b15510b1653f362dca0b790670855442c5a0a2d0b5685e74fb9a15d50f7987fa42f126974bee6c5b2417e61e350b0e827a43c9155cdb8e6832bc2dc60a130bdd8762c3fb6758cb8e6c20042d9260cd34fa97ba43bb60bdb0bed937145d5a630d054587a2c2b161e030b0182f0c2c4616b30eee8322c1056094b062d82f2cd28a322f0e94858b43faa0b952008855443a82342ab066c20042d920c910b489ed34eb194f4d84ad875ec10e60ce30b1e85eb2f69b4dc53186831f43bba3d1eb9a6c20042d92159905cc8743c2b1e1d290eaa824241349554d85ed98c343d161ddd062d98762d29b5cd914368c8a2e29b234b139097ba2c29b0b7d0bbe8544c3a260b1305d985ecc3c6e1ef7053e825f4f31a5c4d0fce87b74eb1a1e7505ed921343c395c4db7c682f74c8994c4d8f6982b543b121564b226c5e742de22e330a8e9a13617b6484d8f458336ae09b16e3061c8555414264e150ad257e36bd821ea6b7c6dd6343bb617db0fed82a2c2b161d8b0645820ac17961f3b0bdd8cc843c2615230b728b4ec68554d8d8bc387ea2eb1b1edd13a95563618021511060882502f31b16c9042e827942c66167b0f3d82a2c2b16))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b53943987ea2d6a76c530f1e98d4ae6a709890f698d352c6a71d0d3aa99b54c3aaa66dcb6a9c78d44cda5652baa9c5754aca60a8b0ed587bb467e616b5066282b146a161f2f0fd78773c103e704d061c8781416f15653840085b243bd60c9b0ecd8256c169a3485040f856943b4a1f210f7497a02d8a7519339c99fe4c3dda33f30b5a8d42c8b45585386298200ad0a70c010f6482a243d121fa9373182502ff2708010f1a8546c3e360a8b0bc587b2c3bd6083b05de828f4c6d27092b9c9c57543dda33f30562833143b9e1f2f0eca87a54664208ef06159fc4c3d16081f04e582fac9f7951938aee8cc8410560c2b054587a2c3dd6151b045d856ec13960beb3b8987cbc89261e350fd785554103e69793f89853c4e3454c93840082ac4196215d119195124e100215d50f4a823bcfe267093840f876942b4a1f2105845fc4e10fa1ed31c5c94b8cef9177138bfc8598cb049671386669468c3e5a50bd053187cbc3dba6312a989c27143cc963138b649a04c13921e3d05de8776c17b617db041d82a2c3d16158b0bc58322c2e56095b04f58306c3e761e7b0f8d9584c178665bcab09d184cb5864482a309c5b243bc66c130f1a875543bd2081f0bd682b349ffa14f134bc5b04e100215d50fca9b424b17a09810aac82fc414496813840096d8c89060bc3217185a54cbc61ddb05ed85f6c15161e8b0ac58322c3d96082b0ef58336c3e761e7b2e5e8cc84b17a098104ca8288411de4fbd33125978e177a1fbd051e876748c726ea5040f96b8c11de09951990820ac18560a8b0f4582cec13960beb27de8548ab5c7087d060493e54159252e386298214cde1942e38400878d42a361d1b058d87c6c15161e8b0ac585e2c19161ecb0415877ac2a5616ab04f58336c2f561f3b041d8cc843f7a5cbd0ece96e8c13015b6384aa857543d920ab3065e83314db460bc3363182ef4147a6ea53d3182a24dcc61fa90b2a87fc41592710304c399ed43fe617fb0af3820f2dcc71787052396bc43bf61e07057a9ee52f4c70cc90f438561c3bf608070b4b95ab4114e38090f2a826d2d8c708010eed82f6c2fb60a8b0f458562c1916082b0a9585aac13d60cdb0bd58266c3e76332131be82604b7461d9d0f3a827d415195ba3a56a8548c3ad214f10ef89a5e43eb2081f0f1c82de2db4759a332de82ef4147a636922d1c207c2aaa1faeacd1cfb042fce5f951c585c68e184a08eea8d1c2f7ccc460bc30f6e9a28c85464dc319909f90c3e5e0a6304a887ebc2aaa081f17d682ef4147a6368a151d328c9b8633210eca9d08a99471e350a8d87c6c1516178b0b6d820ecb38568a38b649dc8cb5861e350a8d87c6c1516178b0ef5820ecfa4577238aea9d88c3b9e16c93f2187cbc14c61faf2a9187a2c17d60bdb3e91c2ef4147a15e90ed298da4103d5523840085a2c17360c5b0ba69de64145a098106028581414720bd105bc8211464a21daabb11c2b14cf055623b4468200acc4753c30f6e9908cd8464223041d97f0c2f161f1b0f1a5088e2d920bbd0bf49308ad84715d52611dcb0ce8477e430f975508e14720980b211d350cbf860bbd0a9e85b6c2bb60a8b0ec5876ac2b7609bb35e157f0e3bb617db0fed82a2c2b161d8b055d85eac2f766bc3847c8584c2f0a1ee2a9e1c773ccd861edd34e187cbc118a6782a6e1c20ac18560a8b0f458776c3db659c38a9e82ef2d3870a6319a0856ec3b760a8b0f45820ac3b360c5b199085d3412a20a2cb361df90c3e5e72c32d61c5d543f5d6ac38eed92b0e15160c8ab961c298c668215bb0edd82eec2f760a8b0f458562c3b160c8b0ef58766c18b617ab0b8d87f6c2e9a1e350f4a823bc3dba08010b64828b4177a77990b02857a4130214f90ed2828843b9e081f0562874448c4a38b126065350ec2861f2f19a0856ec2f760a8b0ec5820ac2e3633210eca878d2c28717f923215050e12c24608bf21c33142dda33f31f608748c71621531177a5190e2d926f830f6e82ef43bb60bdb0bed820ec15161e8b0ac585e2c10561d9b0b558316c2f561f1b199085d343c6a1e6904ca820b4b70614f906629de0adf070cc523c19de0e3b9e1d1133c1c5bb47f954783a64192e0af7070a0d04a056e0e100209c10fac52e0e100216c90555876ac1036151b042d856ec29f208f90f1a8584cbd06332105ee879a4132a1f5904e0820b42e9a548305cd57a0e10020c2b0515858ac3d16158b0ec585aec13161f9b0f7185d341472098104e083304d61a0bdd04165320e151616db0a9e5520e3d161edb0a9e5120e3e5a50bd053187cbc2cba46030ee78231496065c8d358195c0ade07174b0add96c0c19615703b30187a2c18566c03255e56c0e135a1612b581c78f492054b0384238201c3ff608172f9493034d4815d0384008776c3fb60a8b0ec585cac19961fe90458878845c754903b2de9e7c2e2071ec9056487a1c130e1dfb0bfd85e1c2c8e1fa9066882ba2cc071dbb245e5180ee8060c8b04c582a2c2b16151b0eed828ac3c6a169922f89b00e66420bdd3ebe5d00e2d9252fd04e4878f42d3273fd0ee287b74177a0bdb041d87a2c2f160c1b0f8d954329ffb1edd05de9a134163967fd85d585eac3d16158b060d82c6caa1973fd8477977f42f56158b0bed9e7c2bbfb080124fe826042ab214f905a08289413d61e8b05ed9e7c293fb0a210be882004180272fd047c87e843c421fe906628a34411563ec10ac58fbbc2fd670b504a05cbf614721faea97ed0bf49d7a3320a17ec2f74d9fa16993ebe5b3f62d921e350e8d82c6c2e361f1b0f458562c3b16178b0a9585aac13d60c5b066d85eac2f76083b0b0987ef4177a0cad39be823bc184a0c691e075cdf63b8a747d31bec57c42eea0b1cbebec20042d92169504ca879a411de527d05458312c2e961dab042d8776c2b7661bd0fde82ef42c26159d0656826b4105a08b133de8773c29f270bd0f8687d042dc1527d8f65877ac88fa65bd05de571f6100208f90ba085de2e8fb080104c087d64e179447d851e85974cf7a1dcf27de8207ca0fb) (ReplayFast.packedGroup 6 0x596b0f9685bb42e9a536b0b3a9a3ac14e21f070bfd82f1c2c2e1f05198e879542ac568eb8b6487b2417220cd10616820b43b46086305ee8c8743a5216e9046a87ea43c6a17870b4a877ec3b8e0884a9b5c7b242a9a22210f538569c19a21dfb040385e1c110e456b8fd49e5ae3a620c70acb5d7ba4131d696b840085b24f682473505589423414a23dacaf35c21f42ffa16f7064f8797c3fbe5c6aa335c74a43be617e90f1a5a9ae13860802a535c7b5429e5726b84398598c3af60a8b045d5f1ae19da0a4cae35c21f4156616a30f518268c2b461cfd0f7e829cc52ed686b8add82eec1516158b064585eac133640aaafd5c76ac2b764fab847c8550c2c2557ab920e8c5fc105615433be556eae2d6609b337558784c2b761dbb05dd82a2c3d16158b0645820ac2c36175b061d875ec2d96152b066d85eac483a14f9047c946cc2baa780ab755c2e8c2be609f3047e830ec1476163b049d82a2c3d16158b0bc5824ac3b56151b0f0d828ac171614f9047c890748957580b0f1a5e2ae877a5f2b0b31973642ec608bb3055dcccc10e540aba70499cac11f15f2b847e921cc18761e130545900aace57080105ac8220c5dda0980b595c2f6cbb7a1fdab995c7ef4f0020bdb0f099f4ae3d160cbb0b315b4ae7d82081731e98201c108e5c8ca295c5b2413e61df30f0985eecd2021d8b0b8d87f6ce8661e34af15d85cc2d916e2b8b6293ef29c57414304005d8ae2d9208731d2d8782c2a16156916048584a94571d7b0b6487ef42f7a682b0439990ac6d8d6c2b845d856ec2cf679010f09590ae2fd216f3255989ab41265682b8f058582c2c26236d0f19580ae7d82094ca015c22ec2cc57fcb857685b4410e16fcb867285d9418dd77cb8545876ac11f167cb86768cb1a8f970b0305d1853e4a1660a8b0ed55cf2e100209f33ae582664189e14f904399cccc3b5575cba265823e43b5617ab0fd582a2c2b161d8b0415875ec2fb6097b04398244c2a261d13058985c4c2a6e15f70b278267c16be163f049f829f412fa0a332a65857742d9233210bf4916f2a9971e150b2e9d7ca899708010b648550c2f0a794b0a7c876ac17560a8b0f45820ac1356086b0ecd8256c15761d7b0f35832ec3dc60873053e9d52c66421d550bf4877a415720ca139c55d52e2d920bdd04b49c8cc2cc5794b8b6482c0c643a09130a898744c162617130a9b857dc2c9e099f05af858fc127e798b28259b12c454e08010415828ac1516158b045d8262c90956c4b840087554157209ab0ad582a2c3d1608bb0b459212e13021e591d385412e100216c90f1c832841642081f05f29362c2fd2638b05458766c12b60abb0f719ce2e3b5a1ecd05a658e2e3bb6167b0bde828cc2b3a75f2a6c5c5b24c7ea1e1b0f45830ac454d798b840085b24ae16648b0e9482f742cd2428b0b31879648d161f2131fa8292448fe161aa345c200413020c8b0b4582a2c3d1615cb04e596bca851708bb065d82a2c3d161ecb0b0d8772ccc15648b8400820ac18560a2b054587a2c2b1615cb04e58786c131663f504c085b04b5e5770b8ac5858eaae1716c90bf4827a42f3a5b0b84a49e6b42f794b0b8400856ec3b760bbb0bdd82a2c3d16158b0ec58322c105609ab0b0d8766c12b60c3b0ebd854ac2f561e7b0fed853e411f2272104cc92bcce3e66a0ab305c5b243a5263f50b3496bcad41716c905c4997cc2b3a6ff33c0587f2410e679e93779921cae8171dfb0bfd85a5c3e4e3c08bc05c95dcb01708010b6482ef42fd21d2931fa826042d820cc10eb45bfce122615130e8982c4c2e2615370f7b857dc2c9e099f05af858fc127e0a7d04be87acc14661e153af9c5a6416224032b2f9c5b242f7a1fbd0bf4895dc3dee53d2b8f9c5b243c6e082904399e7a411fa6ef3858187c0ca2e576f38f7682c4415920a7131ca8561ab5e70a490b5287c2295e7150b0485823543eaa0b5505de85ef42b3a64f2a679c31c4129a38cd11de593ce100216c9387982ae43a020b0111535c3ce2e860b1104ab92dca81e70c011e60831c42e0e08870efd8201c2f0e15873db9c33244e0a6b738b448250296e771730b3885cdc10ee1e77047b82bdc13ee0bb705f2826243dba0b4d0ad682ddc3da6543325525c5ce454e16c8a8b9c2774f58961738bf4854f282e708010b6482664469608fd05de830ec1476163b049d82f7415161e8b0ac585e2c3b56081b0a8d87cac14560b8b047c878d43a526b0d04c082c843e421fe8a439c20042b760bbb05458562c187617ab047e8266429f177b38b6485e8c3c2615bb0edd82eec2f760a8b0f458562c3b161d9b060d8316c2f56171b0ba6853e43c6a08830eac830b43cd21f94a4d9c78e43a1217a4a8d9c23f417460b590441875643e061e130bdd8762c2e361e350ef985e542fe24080a559c2c6c17761e350af98784a856747333a598743c2b1e1e7d35995d2ce469627213399942cc15161dab0add853e416061e12a859c30ec3af608732e6c9a53416360b030ac595cce2f5614f8b399ca9c4afa54733850f8217c2cfa6b33843995f4ce6670a8b0ebd54cce469627212719823f42f461e1334a6856ec3b760bbb054587a2c2b161d9b0ebd8316c2f56174d0439853e43bba08830fe6538ce1876163b05458562c2a3615bb0bbd973647f4e1e12b919c53e4120a17ab0efc8562c170a0bbb0b09530ce15860802ba19c5fa42f795433843e87a1cdda677c90efd85a0c16ce0ce70bf393f4c10054033b38985b7cc3a66fd3b1e98fb029fa7150d3be9c57b43d3957d38ed58546c117615bb0a7c878d43c261e050b3154f4e2bba3320b1e9c30043d9217e7040b8305c3bf608070f0387a1c108e160705648332415121e8928e9da34c3f5161d3b5a998b4c17bd7ed386008a1943d916ed3843e87a1c170e1dfb0f0385f9c2d2e0a971c04822cc5b6a16d3040158b4e18023eef067682034129a1da705038761cc9a70ac9066487a24d0a668d38ff88250291a7082b061582a2c3d161ddb0f6d854f42f796f538f6485c1c110e1dfb040385e1c2b0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbd3dad854f4142616b30b315fd1e3a220bf6afa3c7ccc2e2e1dfb0afd922b2ae8f09dd34ed59d1e10aa08d90b925ed1e129221c70af4874a2968f0b1131a35cd1e16c6166ca9a3d21b4180163478f649c91c18ae08b70f8785e3c109e1e4f0f079f91c3bf61e870b8b9b5ec2b2e1e07052397234b48d7e478f6485e1c2d2e5c8d1c04905ec152e1e0705c39691e19920ac905448fd32e48f087d05599fe1c3ffa1f130449875cc16e61d370efb833bc3e661717054b877ec3c0e15fb0bc382e1cb91a47babfc3d3a1cb70e7b8735c382acc3ee60a370b1b9b21af70f0c37394356e1e3aae7286b5c3c7b24e50e1da90eeb9761c3bf61eed3cc35761e2e0e171732bd85ad43d6a2100b2c3c33b48b0f080d04a65e61e10fa17e70b4b8e024c2f60c9705038769c2a9a094d0a7a9cb029d0f0c01043e87ed410ea091f0b2f8257c12de737b0f265ca1ef4f67487055985dcc3ee60a373643c2bdcbcd60adeba43c21f4156650870bb7859bc7dde16992c3d98f4cc4f550878f6482acca20e08dd066e8337c2d32087d2e83877ec3d0e1ea7275d8f50417f616070bfd8781c15ce0c1734835741e10fa15fb067385f9c9d761d8705038769c7a826907840182b4c2c1a0c9ca883c7b2415667dfb0b54855cc3a3e16993b03c21f4980e1dfb0afd82d9c19ce1de70bf393aec2bda1d8705038769cd7f63d4104015301e10fa1e870f5385c5c19924ebb05fd8301c2c0e17fb05038781c15ce0be704738305c2bda6bfb0401853d418a61e4d044e87ccad7f70cbd056985834193a094d0676822f2fbf742fb043e577ee89e214f2b6fdc300410fa71fb32bd8e0241116169724a0877ec3e8e60bab8fdc300410fa171720dd8325afdf7087d0f5a82ad4b91a17870423877ec100e1f470b8b8205c13f21ef904599426c196542fbb47d87ad4b91a178704238291c3bf608070f0385c5c102e75bab47dda1ec701253bb27dd821f43d0e171723dd832cc108e0a4706298214c100e1e07040b9588ad6f71ffb15ca94eeae6f71ea70ed3877ec140e1697064b9b5ee7012417aa6bdc7c44139d757b8f888595aaaf71f1105e7595ee19665c9b30bd5e5ee19920ac9054487a24fda5717b84458214c1965617bb8dd821f282f70ab30459832cc11a608530a795d9ee3d0e55bb0efd85a5c70117a7b8f64826a42b52513aa53dd8f4c7dde587b313dc7a1c170e67b50efd8781c2d2e0a971c04991ee116608d33c3dc2b4c76dd587bb26983002d0f7169704cb8565c3bf608070f0387a1c3ff60a4723dd53eee3bf617870bf39fcec8f770c010f648332415920c0904048be6aa777087d0afd8581c3bf61e070b8b8305ceb775c5b0659556ee10fa1e8705c3877ec3c0e17e7054b9c6ee11660cb305699614a83771dfb050385f9c158e60baa75dde474180176bb8600821f415ae0a77048f82a7c2b3e1d1f0fa787974158a16990f768c0845a4209410afd8581c3bf61e070fa387a9c182e1ef91ea09086c129960bb84fc8d8a43df17f3b85c38781c84b56f3b860087b2410fa1fb5043a8575c2aee0b9f066787934158a1eed111087a9c15a229a4ae9dc30ec2c760a8b0ac58776c14567400a29dd58ec11f9793b8e9b877dc3dbe0bcf05629ad02a27716f70edb937c43d0e0b870efd8781c2fce425aab1dc210c572d663bae3582b7a8c77080104cc87664120233b0a51dc318c17e5723b8eca831441209623b8efd8281c2bf60ac71a595b0ee18c631a6a61dda0ec14260c630501821cc11fa1f5515cb5a0ee3bc608430571823f410e6160304ee82e5417e56fdbb5ed85b229fb70c3b0b1d82a2c2b161ddb3ae096f6e2ef6609ab5edc7ba413d25d03065854f6e3c26161304f982e8c15e61fbd047e85f6c3c86158b0f3d830caf3b715bb1edd85eead3b7749b0bde896ec15161e9b0add826343d1a16130eba8250c3c16321cb36dc7ef4f0021ddb05ed85f6c3c261613054587a2c2b16175b061d875ec11360cdb04cd827b489b7080114309356c11fa176304398218c15e61e1d0a8e87b0411e96f5b840085b242f220c6904c0874842c917b5b8b648782c17d2153ca5adc2a2c3d3615bb0f46826342c2609430eba9286a9ab71d030a8187872aab70ab30f1385a5c636a1e64acadc30043d920a410b2082dc42ee209a90ad485bdc3bee165d0b4c87d243d0e0b870efd8781c2fce3ec1262d9096c3b6d625bad8d827e284b7087d33da9716e10a60c532b115316e16ca539aba2dc5b442d3276f2b22dc75ecec55445ba51582a2c2b76167b0f098584c12661e330a818790c94355f9b85e597a6adf37158b05e585522ef3715cb05e582a2c8f37158b0bed896eab7371d7b1b8f87d5410e5739b846c82c92a7376ed30bdb58e6ebf1a0a9ca1cdc5acc8a557d9b846082602bb37087d0f438261c170e67b50efd85fec3c0e17e70b4b82f1c152e38090f42822cc17064ac0af4dc5b246856272aa74dc5b243f7a17bd04ee8577474b60a8b0ba5856ecde060cb10b0982fa4d9357c9b84019726e10a64940b64dc782c91a61d28ba4dc776c2fb61fdb05458562c3b160c3b04cd85eec62c1509b85c19ebc2c1371fbd137585ef2fe3715bb0bdd9e00415161d8b04ee99c6e2bba1fdb1f5d5ec6e3bf60a26ad8dc7b643d720802a58dc20042d9234332c8d8b7b43af6177b047d82a2c2b16178b0ba58262c3c562bd2ac8dc20042d9215bb0fdd82a2c2f160c8b04158b0cabc370b6116f35b86e3c2616132a008218c9436176304a1821cce66659bca50dc23f4643a0c3b0f058a1fa84371dc304015f06e8f2a0b24ae0dc28342a6239c0a60dc7854198a0b1119f985bb4bdd21ddeac0dc5e8c10c629eca40dc20042b760bbb05458562c19160c3b0bd58266c9c5608f93435823f42a72174304c0855d46a8173eb8f098584ca80208631d0e8283abbd770bd04c05b7ae3bf617fb0bc387c1c8ad565ebb8fa8784a8bd72f4106645e7ae131e2ead2cb55a7ae2bc60bc30b118208c50da0c3b0b1d82a2c2b16151b042d8776c1456179b0b4c833141622) (ReplayFast.packedGroup 6 0x16f1171982654d9ee1fc4befbc5b9415ca1d4eb6fbc7e3c9bef179d0aee85bc45c6679db0eed82f6c15161e8b0bad830ec3af60cdb04f6821cc2a3a1593057992cdc11f966f78b8b988ec192d7af78bc38789cc7796af78fda821d413de17110f2687b4c3d4e6e810ed35b3de44e20bdaa67bc75ec2ef60a8b0ac587bac15d64400ac7bc223c199e16e52bbb5c3de3d92087d055987c4c11260a930e9b877dcb36e0c1eabbbd01dca0ee6d76a3bbc21cc3af6177b05458562c2b76163b143697eac3c2647cb190e5b5dea2ee717724bb9a5dcc0ee0b4f0ae7965de3da66176b4bbd81dc156d4977b03b8595ae2ef60770667545dec0ee1d4eb0bbc7b24c4ee1f3336bd9cadc18a61e9704cb85834b5e217fb040387ea415ce1f670ec49df4ac4ef1ec9055985c5c3bf617870b4b9fedc3f52173d0a79873cc10e61d7b05458776c5c6550778bfb981decb822e32a03bc2bc4ef6d7fb78f6485e1caad21d890fd45dede5c661ddb05ed82a2c3d160ceb0ebd827ac3d8a6919043958edef4ae1d650eea87f5413ca16e50fb282b94e96e44b73f5b5e6de154609ceacdbc7ccc2e2e1dfb0bc38789c3f520ad51b3f5fade10027b370acc876643cfa1d7d2df38303a8d6f09e304b65eade10fa0bfd0bfe858dcd66d72b7843e8314cf93562b78600821f42f321f990a879a2a42df174b7b25b87a64f66d64b7b79b912de3f3a0ae1305b562de3d9217870f1387ea415aa1564b05bcb8cc100253370b8097a9ade6f673705879ecdaee6f17253b9487ccace6f75370ebe9ecde5c66179d299b5acde2dee663aa59bc284c10861e12a99bc776c3fb60a8b0ec58322c1996381b32d35d4de8a6e55378a8982c4cf78d4537aa6b879f4ac6e1ddb05ed87f6c15161e8b0ec5875ec6d8e1cfb0bdd9480410e55637ad1b9a404d12e7da70b09568de2d920c492beb908dc12d22e1d1b63508de177a6fd70b09856ec3b760bbb0fdd82a2c3d16158b0bc58322c105616db0a958592c1596153d28609b69adfaf0a030b019eb14142557d78b649875c3bc6160326eb82a2c2e960b3b0a7d82ac4db4e096905de8d89cd9ad4dd78b6d875ec6d8e087305de82fcc2a7a1cfb1a1387a2c3e966da6b0ebd2c6cb5ae0a8b0b6d830ec3af636c705de854f46f8e3427334056b5e2d92174b0add82ac4db4e1e1304b482e8c177a6cd78439826b4a9060b7aaa6bd9d5c11fa4cf1190e830ec1476093b0bee82a2c3d16178b0eed87b6c17160bbd1c0d9bc0c2a7967578400826642b321d99042b87cdc111e1d8f0fc78293c17ee090f0b0785e7418ba0aa30f698fbbc8e22558d1a5982314181e1ff70628824142cd61e6b054587a2c3ad61d7b05ed9699c18897a5784009799c3d3209990acc87664173208570f9b82c3c3f1e0c4f052785c043cfa1d7d302b83384d0af0b79242bc5eac2b1617db17195815e17ee47e70bce9a404fbce4717344b8776c17b617db0fed820ecbd4e0a8b0f458562c3b16178b0fd08586c2eb60abb0ebd8db1c3cd61cfb0f9d8332c3e3609ed04399c8ec2f2a1ff70f1a82314ad2e1e13057999132ad2f0bc30ef18548c17e67d670b498264c2dc6160f066a87f9411b20ca504fc87d1c118e1dfb0bfd87f1c2c4e15c533a35a25e2d921fbd0bde9699c12d236c705bd82a2c3d16174b0f6d822c4135a153ca38bc5b242c260a1305e19545c3f7a09690ab485f7417ba36c7393582a2c2cd60904aa8bc776c17b617db041d97a9c15161e8b0ac585e2c3f420c7b0ebd879ac13d60bcb0f9d879ec3e360873391d8548c2f2a0af30ffb878d4104a163304628583c2ea61ea50ff28236410aa0ca50f24827e429e21f470463877ec2ff61fc70b1385714e7356fe784ca876542c1e1ff704629b7ea8fcf16b30bce90f9ab7cf0ae30622875ac15160b3b0add96d9a87cf6de73ef3c2b84bd4e4666b6f3c5b24b9ce56e70fde85ef412d2150b0f05858f43c6a151b0b8d82a2c3b16154b0eb58332c188a1e31045855b9e17b61fdb041d87a2c3b16178b0a95879ac197617bb0f8d9c8ecd6cd5ce78b64857543cd21569053487ef4f00265ad0eed85f6c3fb60a8b0ac58762c2a961ecb0ef587cec19961f09045885694c34e09532db3c548c2c256b678f1a8242c14261663052882f7451757d678ef187b8c17e61f850aaa8264c1162090f0b0782e443bca08d9042a827e4dca21f473cde82fe2bccf4e6717195b99e81820800a733c776cd8ce0a8b06458e06a8ccf1f9d057093e9ab4cf1fbd0bde85f7475d57267842e89684a7b6445aa133c55a453d636c6ae33c782c2a796c67840085b243bb617db0fed82a2c2b161d8b064582f2c19960ab136d385e4418d209810e90829229f4f16c90fde8871c12d20bcb05588562c11956ba78fb282b9418dd73a78b1e826b410e615f305095f69e14060a12aed3cfbbc91596da78476832c29b4f16f10bce85522ab4f09f31d2d5969e2d920cb105589bd6c12d245aca4d3c7ba413a27d9b0b245869e19c60ae30f185fa9e3e5a50bcaf53c5b243bb617db0fed82a2c2b161d8b0f6582f2c19960ab106349bab2a54f08010b649d09c133215990ecc8743c1202170137138776c17b617db0fed82a2c3d16158b0ec587b2c10561deb064d831ec3af616fb04a5879ac1796099b0665832c415627d2704e485bc4dd597d278b64874a4805a0be90ef4877443dd20b532d8587fd43faa0a8d0f3a82d44d876150504398778c3a156e278b6485ef45c6625bb11dd82a2c2e960cb105f4874a4185648d30f458782c2a161d4b05b5831143c6174278b649071c18521db32ba08e05c18760a3b049d82a2c3d16178b0ba58776c3db60b8b0bde9d6342a7a4c932de35ef1e2bba644cade3c26b4eb816bc7861d858ec12760a8b0ac585e2c2b960a2b05c597a6a9b8f5741061d858ecba760a8b0ac58776c1456177b0fde85b245c6635eaa0e3c5b24702e5741061d828ec2c76093b1a1982a2c3d16158b0bc585d2c3bb608bb0add87b6c14560b8b055893d04898e0be90ece85ef2898f16c90e94825a414a2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171115b085f9c102e0c170efd8201c3c0e170704238581c477a563f85388b08492bd463f8f64821f4905e16e53cdb96f7cf7be6bdf0f7682a8c3a461f230fa782f3c2b9e17f706678200c2fce0817060b877ec100e1e070b838211c2c0e1fa911de922b4febe094f1f798b8caf7bf0aa3055b56f7e15461656b5efc7b2410fa0aa30e9187c8c3e9e0bcf0ae785fdc199e08030bf387f9c102e0c170efd85fec100e1e070b838259c108e1fa70b0387ea4477a48ad2d6f55b7e2e0e333d0efd85e9c11995adf8fa682b3c17ba5cdf175685b3c2dda080d29375737e3f7a44df04a79fd7c2dda769f0b675137e668209510531856eccbd60a8b06458766cbf12174cbfafc3004198a0a71063887d4412620940b3afc7c14663a16950ed19e1bc3c254b5fb53787b22e6bf087d2e358200ac6bf1eed052687a9c2b4e1dfb040385e1c110e4e00b2afc5c1c2e2e3dd90f5a85ccad2bf0a7124afc23441281715fbcf585a3aa2bf16d11eec87cd43e097e5fbd7b87b22bcbf1ec91f6085f9c102e1dfb040385c1c108e4cf30e9887ea294bf71ef0f645c97e1802087d04a687a9c2b4e1da705d3877ec100e0a070f0385e1c168e169704438325c2d8e23bd1c04831c43df208b30f508570c2f71779faf8f875941002419f042e98e7c1332159906279ae3c873d639faa9b94fba873f080104cc82e641202170105fb87f942c1e0af104ca87f1413d61e8b05258772c17b67f8ea0cfd54dcad3e161505fb9c87a9d3f161504e75da7ebdd20aceab4fd81dc100209990acc82e643afa0c150bf28583c121e09953d5687bac13d60a8b0f45877ac18f60bab0e8d82f6c16f21e3505aa8db1c2aa61fbd0fc482e92be3f6c6f0fb2954dcd63d771f8600821f4695a1ef93d8fc2b6419b23a28b58fc3174d5de59ef390f54c7e3bbe16ed2b27820343d4e1dfb3f375347e2e2209cf0fa7998baca3f087d0af185bb4ac9e080d0f5382e9c3bf61e070f338785c2d8e0c6d0f7c87b0c13c5561f8b5982d542c7a630d2b1d8280c99e14a1f84069a07ae43f2e33135d8776c17b617db054587a2c2b16082b0bad8336c2c960bcb04f69af3ad03f1ec9043e82acc2bc616ed2b2787a9c3bf6178705b38339c3c2e7e6f0fd4857b4167a0c9d0b6182c2c13c553ef842e917bc3bb6594f05458db1cd2020c3b0ebd8b3bcbb1d45ef842e984bc9b1d59ef8400824042e0276eeb8f7c7a9c2b4e1dfb040385e1c110e1fa911de9e5aaeddf2e330bed8562c2c960bcb0f709369ad5df0801303b826642b320b0f0ec787e3c149e09010f3e9a15c3f422e330eed82f6c2fb60a8b0f458562c2eb6152b044d8336c2f5609ed0bbc8788ceade564f0f4785e742bba16f10a8e8247411ea0ccd2cd682f3415e61d6904ca968baeadf1ea70ed3877ec140e1697064b85e742bba16f10a8e8e024ee81416f91de9ff2afcdf1ec90bc38799c3f520b3d0e98825b2ccdf087d055987c4c11261f32b537c5e1c3cce1fa92937c74c4167a0a6ca137c2034c736564eae37c2d6413016c6f862e924bcb25e552f343785b94c0ed786f8bdd92c2c6811686fa69793abc825e0c370e7b85e3c2cbe083f0f1f85fbc2e22664f2b278577c2f3a15dd0b788b8cc4d7679db0eed82f6c2fb60a8b0f458562c1056175b061d875ec19b6164b05e5827b47b8e151d35e78580c15ca4dc50579968ba9d5f0c010f64821f415661f15054a82b5c14ee1f0f048f82a7c2b3e16ef0b8882b14cc9e564f0b8f942bc3dda3d410aa68253439ea160d0f068cdc2a15f1d1f283697ba410c60a630bd18776c5d5a0a2f0545933c43bc6154b04ad830ec3af61f830b218c85cf6a25b9b0510830c29a5f09cf0fa7904baaa5f09e5303b9493c2d665f4eac97c2c3c3b1e412ea497c267c2c7e412ea897d215c2ef1612f8b599f53a825f598f0ad985accbe9e66cf241782b94b45d662f85e78573c839d7a2f8b7d958eab45f179d0aee85bc45c661ddb05ed82a2c3d16175b066d821ec13da7bc7048e85c0c2f25782f8eed827b41516175aa417cb8cc3bb60bdb0bed82a2c3d16158b0645820ac2eb60cdb0b2582f2c13da45c135e7c20042f3a15dd0b7897a6ccb5a091d0fa0878843dc14dcf843e82acc3d4609a30ae78777c2e2216ed1a455273e3da63eef324891c44ac1d41cf8bfb8333c156e16572ed353b3ef30e76cf959682532ad9f09cb0f8459b3e10021e99042b87cdc111e1f8f052785c04121e3eef0f6991c44c92248ad2b0782fdc2dca2e330eed85f6c1516158b0f6582f2c3e1216f10bce87922be9f0801042e82794fa9e09990acc824042e02434f0f1185de4d05617ab195685ef2869f5f8f17195f53e2d92594f0bde87ef488b6150b0ab48968454da1e34aca7c776c2fb61fdb05458562c3b160c3b0f3d85eec4b421e3305058584aac9f16ed22c35993e3d4e0ba70efd8781c2bf617e70b639583aa49f085d04f29a404889e4d8f0eed82a2c18761d7b12d09763a889f0801048085c04bf1e1fbd1b6382a2c189615cb3fc7c7b84438d5f8f8eed85f6c1516158b0f658592c17961f090f7082522d71f1e230bbc876ac2f560a8b0ac585f6c94555d8fa9ed821cadb1f241b0f535363e10ba09e5348087ef4e4ce17dd110e5663ee1ee553736fb9863c3d324df6b0c7c21f4b01e708f304785d5c2e22179d0aee85bc45c660ac50f698776c17b64711324882a2c3d1634ad0f7c85d6c3af60cdb0f5c827b410e608030a8e87b643b261d56b847c3004d5ee087cb047cfbbcf61e090f0bdb922b42de20ac536fd831bcd74e77b6bd87c21f43da6471132489383c2e22179d0aee85bc45c660ac51a568776c17b61ef9054587a2c3d72175b0ebd8336c100609ed043987b642a3a1d930edb5383e2e22720f26fb5583e1802087d05628d2b43df21eb90b5c8c2bae41f080104cc82e64dfce0ac50b788b8cc69660bdb0b0787a2c15ca09eb0fe25603eb1ee67f727fb97fdc2dca57770f9b965dc121d5ff785a782adcb2ed4ff7842b8595c2dca4976b3fbc2004fbee577704cc82e642c1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010f64821f415660cbd4d1087a443b221637055485d5c3da609893e7f85c5c3e2e1dfb0bfd82d9c19ce1de70bf3955a418ce15e70af687a74147a160d040682ef410060bd7045e8b34c5d5a0c730f2b8775c187a1e630a7a85cb33443087d0559832f4c9fe16a304d1829cc3fde1ed304c4933fd30421f494ae08261c170e1dfb0bfd8781c16ce0ce706338579c152e15ed0f4e830f43e6639ad0ac682e34125a0adecc10c30041812c0210efd857ec16ce0ce73f2f825042bda0ba10f4e700863d0e0b113cbd7ff063d920ab3046e83374186e1cf70bc78597c107e1e3f0bb785fbc3da609890b4e8339c15ce1dfb0bfd87a1c2e2e0bfb0ff38bccc9d763ec169e0c7ad4c2f593c184c092b0c2b75a3c18ecd85d3387831dab0bd582a2c2b160c3b0ebd82eec5bd9adc18f6482acc15aa16d52c566d7062e2ed5c18b5a85ccb2b831e8772e0c7b243e920ac9064488a045e65b9c18f6492dfc156599c18ee382f1c3bf617fb0bc387c1c82ddb1c191a582e24b98216c9055ebb3042d661e0b0a858584c2b761dbb05dd85eec15161e8b0ac58762c2eb625d30b558336c10f617ab0b8d827b429f21e3504ca829a4173a92c1044187c0c163992c1adc185e4c1639a2c1860087b2416e21d770b5b87854198a745af660d1ddcb7565fab05458322c1056161b0b6d875edd18216130aa1823e42f56158b058da5d03d1831dbb05dd85eec3d16158b0ec5854ac2f56171b0a7c823e410e6179522556fd063b565fab0a7c82c0dae8216b304858782c82e678aaeba0dbaac10e59741861d8f71d0e825c6705de61d0684ce16c8fda0c20043d3209990acc82e6410ae1f3705878223c2b1e1d8f0fc78293c3ef21dab05d585eac15161e8b0ac5820ac3af609eb0bed82eec2c2616c90f0abc5043a5264ff0b078339552820bbd05f6877b41449a9418b648e96c2fd24ab2f8a0c5774177a64ff0f058583c10e60ce50ef89a7a3fc8308014320826642b321d0f0ac787de51c8360ff47007d9062f0e08470efd8201c3d0e1ffb1799823230c836aff0f0abbc042cbab24104ae82e3c113e0a5f051fb8c0364838241048a85c3c2c3e1f1f0f4fbe80304831ec9043e82accdffe0ce50bb2bbe0411ba0cdd061b85e3c2cbe083f0f1f85dbc2fde1ed304c485a7419ce0ae70f73877ec2ff61e070f4385c5c17f61fe70a93ace043d6a1d350b99985ec2aca0c5326197be0618028f810f20b8e031f031ec90559b4e051e020895064a82b5c123e16ef247f826243c4e09270efd85fec3d0e0bfb0b4cace06a68e0cc8e9c0c21f43ffae3818f6482acc1712f98104ae8237419ba0c370bc787c7c107e1e3f37ff85d942fde1ed304c485a7419ce908105737e60610fa0ab37b4087c4c11260c9305b9874dc3d3e0a3f267f9bffc2eca0c1f04c499b6c3dba09dd3dff85ef4147a169d05888d12419cdf6818600821f5a9021f99062c8315c2e1e1f0f05c78213cdffe0ce50bb28783c2a1e1ed304c4825943c4e09270a93877ec2ff61e070f4385c5db9031f870bb387a5c3dce5c8d36bd833242f1a77d2ea40c7b241566e301048a82254192a0ad7044f82a7cdffe17655440c5bbc3da60989247f8789c124e90818efd85fec3d0e171705fd87f9c5e663ec111f783323de030c770a7b9656cdffd8f018600821f5c6020875053a8575c2c3e0a5f37ff85d9413de1ed304c487a7419ce0ae70efd85fec3d0e1f872e469bef3c6030b896680820dc3fbe272111a5833942eca0b6f450082fbb9a0316c97d009bffc19ca17650e8699b6c3dba09dd3dff85ef4147a3a5b0545856ec2c26609b047d85e2c3c561d290f1eb3804f56e64ff37e5875bc3da60989204685a649afe7352e700dedfc2ead8e018ed585eac1516158b0bed82eec3f7a17bd2ad38784bf40316c90e8a8335c193e0c2904d9876cdf0018a01ee008bcccfbf63ec10bf38205c3bf608070f438211cb91a43beee00c581c619a6b7af600d73642a360b1b0b8d82a2c2b161d8b061d942cc2f5617bb27d5823f3f003e8015c00c3394c9fe0a6ecc00c336c3a39e801ae6c88d2c2a36171b0fde85ef415161d8b0f6e85b6c2f7642b30a9e87d8c2c256fff91a587ef42f7a439b23bb99dfc74b57bff84008776c17b617db0fed88d2c59a60a8b0f458562c3b160ce50bb29acac1356175b0ebd85b2c19b617ab0bdd831f413da08730b098784c15c6150305818740c3ef21d1d055c828042fe16aff8b6482f242f9278fea97fc5f9c2d2e3ec118845f3fe2e661f3304459747299ff1eb52e468d7fc2e6564ffa0469b4acfbf578ff8aee99b6ab1ff1dfb0f13923fe3da609890f32543fec1561ddab07fc76ac2f560a8b0ac5875ec2fb60bbb2d338584aceff0a8b0f058c982f6ff1699283e56dfe7d820b1114a852dfe2f0e16972efd955a2c6ff15d525858584ce7961e12b6bfd7234c7a54d7f9f60820343fce29ef04ce515fe10020bcb0bd585524129214f9047c85b04a379417f8b648572c3bb63cb2b73fd8edc8cfd4e7f85599e9fcacff087d253d82aca8cff08693bcf5e9fe3d6a5c8d0bc38291c3bf61e070b8b8565c196608b304698adbcb5e1747fb1e98ad82a8ff63d32606591fe3d0e2e71243f5e1fec7a63eef2c3d921fe10fa1e870ec382e1ccf6a1dfb05038781c2d2e0ac7054b8e02413f21ef9284d822cad77f0c011b14821f2e77f16ed1ef954efe100215210ffa50efef6e60c00bedfd786c10015dbf862e9adecdbf54dbf8b6a853caeb7f087d215f966fc695a5b1b0f7c566fe3e8e0cc70efd8201c2f0e08872b00506fe14aa14f2bf5fc776c2fb60a8b0ac58322c10565f9ab35fc31742dda080d2b279993ce4bd4abf8b6485fa413d25b0ab15fcc824100142bf8bf38205cb97f1dfb040385c1c108e5600aa5fc7bb48a7d64bf8400918fc3d3209990acc8215c3e6e0b0f04478763c3f1e0a4f269f82a3c17ba5b3f3d9f82a8c17ed7b3f8b7285de2b67f1dab0bd5983241516158b0b6d85f6c17760bbd2e338584a9a7f1eed229f82fdc2dca512ea29fc3004158a) (ReplayFast.packedGroup 6 0xad7053b8247c153e159f05178747c2d320cc50588b63467bb21eed52087a34618021ec95fa8a23462c820b710bb885bdc3bee17b75068c5a643e921e8719469bb4b7ea30c016da8831042c6e1d370f2b8775c3aae1699066282c447bb21f07044385fec100e08976ad076d463a1aad510b4c82c4546a27ab769a8993fc3f9dd3518662993fd6c22156ed1a8c7b7c115e0cef0b6887bb4198a6f5305387b5463bbe8d50d6a8c3005d2a2087cc6a8d93fc3ade0c6f0f698203520a209894d50afe430aa31e270493877ec2ff617176ad07a5463f6a08756e28878bb12a316c911a5ac04531c21d290b74aa945d7c1c15185ddae1442b161d592b9977946199af851472894ccc2d66c490c728c200418fa5fab05458322c3b36174d562882af5c0a24777046aae1442ec61612d528c300410fa1d0d75c887ed410ea15d70abb8247db8a20ccd7c28bbf843d5ddc5185cfa7146198a0b1131af6b146177a3a5b54a08218c2b1665eb0bd5853e411f20cc10a9c82603f0a31f2d2f746e1462b760bbb243982a2c2b1617630b7d85eac3a160b43047c641463c2a408cf028c5acc13e61df331bf8b0243c25bf91843e98f4c7d823eef2c3d87a1c3b0e0b8733da877ec140e1e070b4b8769c152e38090f26822cc3b064ac0f5c8c33155e220ccd71c8a4e443e5aefe1055764e46e29a171ef1c8c2c457d22dd914a4887cb5dfc2086eeec8fd645de221f2d77f0826db9b2316990f0a9f90beb230c010f64b66443d2209910ac887645652216ed0b4cb4a43b323169905c487854fc8663d338a68fb05c92273530f6e97eac3bde0bbd0545a2d8474b5be91843e877f42dee179d0f6e82ef42d321e15051e824f48c72477745b087fbb8d230c714348c5c1c110e1dfb040385f9c2b4e602ad548d297cbcbe094cc548c300465021ec8d948dc53417add291843885c1c3e0e1dfb0bfd8799c178e675f052c853e42f5660c90ac582f5c1776080d39a38584b2923714d0bef79246b75653336248c2354127a77b3047e905cc43da0c3af448c3004197a15fb0e838339c3bce09410f44826742f421531045e60246180215fb0673825043d121e9cf788de2342eedaf11d160830043d92087d0559bf4443e26089305b9874dc3dbe1eed0b4c82c443c2a3cc13a2d8f764cabe08870efd8201c2f0e15870fd4833243fe2491cfe88c2acd3a22dd118fb99eadb3a230c010f64b04443d2209910ac8876a43b021f290eeb87bb42d321e153a2d821c42e0e1f070443877ec2ff608070b4382f1c112e675f7088d4bfc3a4a0a08e088fb8443a3e1eed0b4c82c4548223dd8f708c5a6416221e153f21b58456c231eed4e08758463ebe1e3d05de993fcc7a609dd1f6091ddce6a608d506718584c2b760bbb05458562c1916172b064d8766c12b617ab3d049b4242fea2b76ce08e90447bb223bd0bc38211c3bf608070f5387fec102ee810d208c5c1c110e1dfb0403857ec2fce15a77408cfb04f381a8118a7c823e43ab2155919aa6c047878225d30a7c82a2c12b215bb2fd58584c3c2633410631bd783dfc3175563f091ddcef660ae30b09856ec90e60a8b0b1c96e6b8fc316b3255994ccc2b1616390bd5823e3d7c30b8961f0878bc115e172f0f2b828bc2d6e16990f0ab578387c3c3c112e9853e4151609590add97eac2c2633412dd5bd786643a090b33997578610fa0ab3204698f4c7d823eef39a9961ec105e1e8705c399ed516c21dfb0f0391ddc2d2e0a9706058e024f0f608b2c0f0d7ba42a5dfee18600821f43c821799042c8316418ae08b70f878213c3c9e0b810f0a85b25c1c21e0f067288d2c2d32b8e10407a63843a5216e96970877ed69c1d2e18f6485e1c3f521655487082f1c2ff61f070588833147bb20cd1053885a3c2dda596ada70c2a1c3d0e1dc70588833141592675f1ce38282371c3165961e0853e331c3082b0f1582a2c2f1615bb047d8584d7e821e12c870c331541c1e0e18ee2b038341c30cd10f82703861712c56104c482a242a1e176511a5a3d843a92d560c7b0c7b2415669d610fd485e1c148e1dfb0f038289c2b2e8b6123bb8302c29e60853052a85c9316c316c92dd58277412725fab05de823e4151617ab04158562d52821d28ceb0c315410120b250b1385fec130e0b110564755863e6a5c8d05929ec6c2f0dc5618b4ca658418aa0809215e82c9332c3c6610b6487b24156616530f698234c2a1e17652fde877ec2f0e16970fd4853cc2dd21cf30e9491ddc18560a2b05aa87a2c2b1609cb05f582bacdc55c661afde877ec16ce0ce75ce0857b43d3a0853052a9df25a0c27736d930c30042d92087d04e4821a563821d65067285d942bbaffc14830879043f320c59062b822dc3e1e084f0f278783c2a1e7e5f04c487b4c3bf609650f4385c5c124e15270bfd8781db901d0618bc68332320c30c010f64ade842c820b710bb8826a42dee1df70edb85a643e921e8719469d9eb6f430c010f64821f54b420875053a8575c123e095f0baf825bc13de09890f6987a7419ce0ae70f73877ec2ff61e070f4385c5c3f0e1e970a9387ea4b91a3809056a87d242e6609250f32756863fce1e971f609b5eb4b431ec9043e82acd6d421f1304498324c15260b730e9b833bc183e70f7267f826255d4217fb05fd87e1c5e661fa923dd82b54b1fe1e86d750c261c15ce797b0bc687a736d4392a137e5859bc3ede1d57204687b4c13129aa16d50dbf4ce6a59aa18e9a972343f0e08470bfd8201c124e0c27298964a863d920ab37c5082254192a0ad7054f85bbc91fe09890f138249c3bf617fb0f4385c5c17f61fe717998fb05a7820cc8fc50c21f56a420c534990858dc3dfa1fef0f6982625fe421d352e4687e1dec8217fb0492a2c83fe43f3210b9782155ce421dfb05a382d9c19ce58b70af687a743c1a1db8f390c7a1c3b8ee5c10664824943a4a2f331a8082fec2a6a17fb4590c249c3cc9f3219f7982ef4147a507cc990d93fc2eae1ed304c4a74843bf61e870b4c9bef33a43087d05b38339c2fce15ed396087a736a43))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c1b05c18c4bb1313da890aa2832d42c260a1305e1a0624158a09cec0c4c3314158a094f05e78573c199e16cf053185bb4101a0c5d5b8482b3c129a1ea70efd9fafcf30efe090ea776a2618021ec9043ea32243f6a08750aeb855dc2cbe0ccf0b8887e7c15460c5d0b768793494be7ebf059482a64eb1a6f3ac644c30043d92ee09584485dc411e20ab73def85ddc2e220c5d04069593c3d4e1dfb3f5f8339c4b5a17bcd844e1c24179e15cf0b2b85b3c2dda080d062eb9c256e128691554882a6452c27ebf7b84dd634159db709b3178305582121d4ef384c2f0c2c261d450aa761c2615460c010f6485c457212a3090f48826442c6e0bd70b7683174101a86910fd868c2610fa0ab3688485a8c3d4609a30eef85bb418ba080d1ede89f2c9b9e0adf0f68828f42f5e17bd0ea2a04248001b909843e82acc3e2608930bef8585418ba1f333e609593ba21316152edf99afc3adec109bf5fbf82302130a6305097f8264b7609f105458572c2a91ee098f6482acc11ba0add041f825cc2bbe09cf274f9e6dc18ba1711328f7e826100216c90eed85f6c1516158b0645820ac17962e1304c07482768121ddb0545830ec3af625a163f88204c126615030579823f43ca60872c604e1fc55fe25d3ada04c7ef42f7ac3f14c04a51c42b960a8b061d8db1c2c16c7f0cc04c28ac91a6158b0b05858ed8fe1f0098b3d9ab756ee1d0098eed85f6c1516158b0ebd879ec10e60af3308077fc6aa120863287f7bfc6fd7e23bad7f8c5d150fe2234b061d858ec1516158b0ae5828ad28e1c7f192d0878cb0fe31fb90ba28a1b548e1dbf18ba89bfd337e308010b1e9542410e60b4d04f982eb414261d210ea287d141861c3f1e97885b2307e308010415830ac3c560a8b0f4585e2c2b961ddb054d823ec12921fbd045085fd417ea0a430b1e8e5dc1025d9f18400a1bc410560c2b051582a2c3d16158b0ae587a6c3bb60a9b04c585524129298f10fdeadbc49b8e098d0f4687b0411420980db78c20042e021d7d11dd87fd4183a0a8cc378c20053ee298f16c78856643b3282f179789de6c7655f2f18b64874a5a5e3417f0af482a2c1292479b05e560bc62f7a5b0b0eed85f6c1516158b0eb582f2c2a92f4f18b7885b243a524abf0f7482514181dc4f185629d6fb09e31f4529537e3c62d921ee90618763c791e2df70cc78c20043b6a0bb50546723c69b8e098d0b098204c168a1d033f5f87ef528e21dcd04f99f4ac3b95df71bf5f85ef33ee3099b0acd8562c3b168f718bed85f2d86e1b7718f3d855ec2b16178b0bed87f2d86e1877198e09593bf6e32b2d0afd6edc69c569b70edb8c5b1413499b718fb68248dc8e1ab718add82eec2f760a8b0ac58762c10560bcb0fedb0dc728e217bcc1b8c20042d920c130add876ec17760a8b0f458562c1916082b0eb5879ac2f561d290baa8591417a209810f2c9c5743a09e9718f7c9aefc13f1c9718afd972fc3ff5f1718eed9fafc15160c8b169d785c62cd61e6b054587a2c1916082b0ee5b59c33ce315bb05dd82a2c2b160c8b041582f2dace32d3b2f4d659c6182615bb693882eeb8ce37efb3c3f619c62e0e56415d38c77ec2fce4c0ccd38c750416a1ea718f4595b3b54e316c90eee82f74643a093d0e94749c61516158b0645a89c65a76457ee138c30ec5c122e50fe38e31c42d6653db22959e003d8e3749b0bde92d6c74b58c71a22d8caecd856594f3055651c6f68e16c8f238c7ee548e316c97f208567500e21529048a8335c18ee1d0f0b878587c3e3e0c9f0f4f826cc3b66ec010eb2ae00300e3fb4163d882574106e14f705c78227c14be1fdf051f89c8446961e150672993fc16ddc7b18f6482acd64c29cb1046e8337415ba08f3061b873dc2f1e165f041f878fc2f3a1e150b64b1ac42ede0ce55c7088d2d31c21d296f288337d436217ef0eaaa2d848eee093d60a88584c16220b6306718577c19da080d06368799c12ce1dfb0bfd87a9c3fce602ad0d8c26243da6169d067382b9c3dce1dfb0bfd8781c3d0e0bfb04138549c5e6609c5247f874d41991c6b18ee2bff042d92176511a5ac04531c21d290eaab794516c2080133fe853e411f209390f1c97cac16060b5949e08784b3963fee144a88759419ca17657e1883335bc62c6314c589bf2c3fde0c1f0bdb85d5c13de64fecc58c3005816208410620858dc3a6e0bd70b4c826243da6543337de702c618021ec967988590416e217710b7b877dd41a1cf318600821f50262a9315698821d414ea095f0baf87b2413121ed37b188339c15ce1ee70efd85fec3c0e1e870b8b87e1c3d2e15270fa48e024101217330fd48249415aa48fed698c7b4d7262ed517368857b416ce08e70efd8281c3d0e0c0717998e2e37263087d05598324dcda217ded498c7ad43a6a5c8d0bc387e1c3bf617fb0b8b8249c15ce9e30c098c25bc19de1f6f46a8778c65d5af850cf18c300410fab631043a829d5ec6309891ad66d8c613121ed3247fbd904124a1732e318c7b2415660895064a82b5c14ee091f054f8567d51018a318f69923fc3c4e09270efd85fec2e2e1fe71f60822cbf86316c90f6482acdaba2301d0e9485ba508620895064a85bbc2d320b115218d23fcaa0238b8c218c30043d92a0310f48826443bae17570b4c82c443dda17b104438201c2b0e38b8d018c30043d9288d10b4c8743416229bd1060087b2410fa1fb5043a82e7c12de1eed052687a9c3b4e1dfb050385e1c3b0e5b52cde8c21f415668dd10f898224c3dbe0c1f06778b0b43dda6f530b44833243d0e0b870efd8781c2f0e0a976ae08b0831ba37ab7327fb6a8418ddd5d18b64b33443a52082b0515878ac1516158b0bc58776c2b76163b047d8584c3c263dc705b18768c66b6fcd151608555d5aa21d0d043e82acd95a21f1304498324c183e0cef0bef933fdcda30989040687a7419ce0ae70efd85fec3d0e0bfb17999e5eb95a3087d0559a3545daa209a30ad1873f43dfa0a7333e582b7bf9a39cd105de8782c9b859cd184f9821cc15c60aaee668c5ba5d1a2) (ReplayFast.packedGroup 6 0x9c9520c82a2c3bb615bb0bde8a47417d2093d04398c87416f616430f4582dac3c89a419861d875ec2df63a5b047e821cc2f7a563b1f796a066f3b6291ce40cc776c3fb60a8b0ec5875ec2f76a7e90439680663bb617db0fed82a2c2b161d8b064582f2c1996381b7e5463fa62d92093d5a546dfa62d9217dd233565fa6199a59acf3f4c7d541889a7e98ea282b8c2c2587e985a29b0ebf7d316c9064585a2c13160a8b0f458562c3d361ddb045d856ec15360a2b0bbd87ef42f7a081304f9821cc127a163d0e9482f742cc60c7d0e8194efc191995e9a1cd9916bcbd3a4a90eb2830d43baa1fd50b728279415ca1f655e3487ef42f7a16dd051eb87a41786a268f0f4c21f41566d6e90efe82ff42ffa17730fb9858dc2dee1f8f0f2fa3da4eb1a663aeb74f8ba43e9e17f705e78333c156e165704e78753c18ba23bb3ac685b3c159e5da70406833b49d9d92e995969e61bc5d3dce90f8785e3c3c9e0c5d0b8898adbb9d30c010f64ac3a410820c410f488764417521d370bab87b4c18ba79db11dd9d63414260bd70eeb8768c101a0ced1af78886c1659b0e98f6482acdcad217a90f8a82254192a0a770f0f8247c2b3e16ef0b37bdda51ed3c2697cb47dda610fa1ed3062ebb5a418a679db11dd896eceb1a1613050985c7c15161d1f05018203416760ced0a918d7bc3f061dfb040187a9c182e094d0f038581cab19ed69bb9b87ccc2e2e1dfb0afd8789c2fce6bbf0b32795a6158ae168d2b4cfbbc939e6dfb35d37e5a6f3b625bb3ac68b8cc2c260a8b0f25859ac3d3675c14c78918ec9b8de1698b88b59a57cd2165f0bafb9aa37cd3ce69060f833bccdeeae69862e999bb9cd3f66911ddbb823ecd39269062e9273bacd30c010f64859042ee21f710ad4877dc2f6e1db7043e831743da68551238899244c4b60964e934f89a42d919269aedf9ae9bc4d309c9373f689a6f3b61612e134d3a6c3f860a2342786f1a63bb617db0fed82a2c2b161d8b0415875ac3b36095b061d85bec13361f3b0bdd8584c14260bc30501a21a42afa98f10a91621a61002e0690acc87664188a0c0ef034c300410fa4dc7047e87e0c148616436654b4ea53b521799062b822dc3e1e178f0bfb85c44131e34ad056285bb43e8e0cc70efd8201c2f0e088711de831c440fa0a0ee9d4c21f415661dfd0bb987dccf56e0a63043196e6c2f5d9da9860087b25f552d9a90bb8823c4156e17770b8885edc18ba1ed304069593cbf1a1e9cecd4efaa43e9e0bcf06678273c3a9e0b4f0b67831743da65da72b279cadc3b4e2caf3e7f6faa6158a17115c84b5aa4123ecea98b7785c7ccc9eb6a9862e9593bad53a6a90b2fb9aa618ba708ed354fb8258d53b0492edf875bbf5530c010f64831043d2209910ed482ea43a6e165705eb85d5c158a17110b7683174ac421fb0fe54c20042d9265a736d382ac4934e1d28e654c5b25a9521e3d5a54db9fc3a51d4a98ad6958ec60fe0b4cd254eadc5b3e2f0096c24abca43d321f0f064785e3c109e1e4f4604b81242fee1711706485f6c2b160bcb04a4b232418ba1615055198adb5e53cd2905e18584c10261d450fa282f558e520aa3522471ca7765216af7064b812376531ddb0bed82a2c2b16154b0ecd8256c187616fb05e582525369216af0400b8125f6920b4d05d685eb411421e3d7d04734a61002173141e4ae0a42b6a1db505da85ed43efa09d704bb8787c18be1e5f0eaf854043e02fc29046785c45ac5223bb0eed85f6c1516158b0aa58256c179615ad05d6825243c7af8f12fc7875157291d6298bcfb30a43bb60bdb0bed82a2c3d16158b04a58316c1796154904a4827c42de21e6f1a00b70a43fca09090ecfb13c43dddfc298ba28788c2c25dc298f6e820b43f9a0a630aa8730a62d921fbd0bdea40a42a9209494a38857a491a6160b050e858cb705308015be485ef5c192e0490acc82e642e02e02904a4a40a6677615caf014c5b242bd216c91719874a41856ea7106159234c3d16160b0a8582fac2b49b7c984008776c2fb60a8b0ac5820ac3ad60c3b05e58552412928bc90acc87665e9e18bc992d0b81258fe208130499b40242a061e53047e60f263d920ab35f6482254192a0ad7053b82c3c3c3e091f054f8567d1812e0490fa7b83242e2216150bed8562c179609490b04b23242dde1ed30f328789c124e1dfb0bfd87d1c17f61fe72b076fb261002f0c90fdc82b142e22ecc90ada82ed42f6a09d704bb8317c3cbe1d5f0b3e855f5b9921ddb0bed82a2c2b16154b04ad82f2c3e7609490a918584c3a8a9b4905d685e7c2ddadc48ee64ec1244776179ef664e432410ae1f3704478763c3f1e0a4f0f3e875f5f192e0c9582487a3bf19317db0ac587cec2a4616130ea28303b919309090a84be823e193a44955a48233d2193eff17024783263f7a17bd0f1e858f46d8e0a8b0ae58252528e20c2b0b15878ad07e21e8b0ec585e2c3a96155b0fcd823ed37e1fb498bd1b7fc473fe08fccda4c20043a42f8f0d5a4c20042d92174546048284c2b6a0bb50bda8275c12ee0c5f0f2f8757c3e02de490bcf88eec3bb617db5ca482a2c2b161ecb04ad82f2c175a09490f7487c2372931ddb0bed820ec1516158b0bc58552c12b61d7b05e587c6c175a15ad39d3825243c6a15557c78779262ddae6492456831747dde0c150f37bf82413e26f9b0bed79927b89216b5065a833142d5e162f05318767c18ba564f0f538769c3bf60a073cc38325c3cde08b30b2c87b4c16f20c390f77771261802080d062e9593d0d22aa910f5382a643bf65c1b6df8829c34893080104cc8566417ee174505bc761263b5617ab0fd582a2c2b161d8b0415a3dc360931615056285c44cd7de0498600821f51812d20973c485e643f3217f70b888263c2c2a0aa3062e82b14ac9e5b650e7c79e2610fa8989056b829dc123e0a9f0acf87d3c2e3e1615055183174158a17110b769593c3d4e1da705d39993c3bf60a070f03857ec168e17e7064b85b1cee3e09f90f7c828bc155e0b45148e8284c14064cf10fc185ee41006)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce50bb28583c121e0855055985a642da20c0f132885b8c3d1e29610b8387c1c190e1dfb0bfd8281c3d8e169705e38329c17f238090542826d412c64dbef53cc7594142a177905fb629e62cba0c010f64a8b0590f21e9104c8856443b021f290f2b8785598f21fa172389d5eb98f37f1b0f098768c2d320cc505d887c1c110e17fb040385a1c178e1587054282b2410aa0a08e43ce7ee50772178f0b2f820fc3c7e0b2f066fa5ee43f42e47126bd6fee6fe36d7b90b0967ee63e1e091f054f8567c3a3e0a2f53dca5ee3af739c395edc65ee62d320cc56c6869ee63f42e4710e8887d3bf7730a710f8385fec18ce1d2d0a968768c2dba78010f096cee6125e169972ec64ee62b76177b049d8f71b8773b339040060ee63a1a7f1b735c6f6e78d7216c904ee857752372609b04398776c3fb699d9640c8782c12160a8b0ec59e0bc1916154b041585cac1996b1390e949bf6c3fd209d1419c646e6100216c90ebd823ec1516178b0f2585d2c3bb61e2b0bde93a6d4e721d29589c82fa41682386cf35cc78557572c6b9fd5ca5ce56271fab9cb9cbfce3757316dd04ee857742d921ec96e5c875ec11f60a8b0bc58776c3c56a7390e94ac4e42dd214f1625c772e7ce72acb90a78ac4e3597316c90f648584cc1361ddb0545820ac3a5216e9625cc5a6416220ac90f438261c3bf617fb0bc38591c3f52a0b90b9a8595419d276f30497682e6e2060ae90568824bbfe731fbd3c008776c17b61e13054587a2c3af60cdb769c9356ce6559739c59cb9ce6f05ea7398fde85ef42bba3a5b04f682a2c3eb615bb0ac596f6c2c258b3984ee9e0bc3f79b3398458a69c41961933984a7824bc2a5e54bf582460ce6100209810b1882d0411820ab0f69cc200413ba1fbd3c008776c17b617db0f098584c15161e8b0ac582e8c15e60c3b044d8336c133644db0f0e82d0411e9b139fd1c82a2c3af6ee3904ee87ef4f0020bdb0f0987a2c15e6796cf71cfd8e42f7678010ec599c6bec731e130b099826c17b66b2b0f458740c2a069800fd1cc236c2b76ca390f098277415e6151ce51cc236c117615bb0f098598c2a061d030e8e688e63dba84390fde608e613ca9b58fe1cc56ec2c7608fb1ee3670e63b3a943977ec9ab0cfb7d8c39900d98afd2871b4398f43ae9c4c8fd94398eceaff64e936efd8e21cf67643c2584398eed87f6c15161d8b061d875ec2f76c8398f099606c2c25f039aa3f991fc19920ac9060087b2415121e891f779474b7fb31edd3c009b86b3fb31fb94eec7bf662f7a1fbd04ee85775d8e23a5b054587a6c117615bb0f098584c2cc6609b063e8740c16f60c8d0f4587ab4153653bed9ecc30043d920a711e6085c1c12821dfb0ff8936337bb30c0170ec821f33bb3a4710eceaedc41916098b7df482a2c2b161ddb2ded797663a1a1eed452c87854dfa69ed8dceccfbbcb0f5d9d999ad8584b33b31ddb0fed82a2c3b160c3b0ebd85eec7b8dd1d98443887041499e1d984c185f042fb1c1d98491a29651db21eed0f0aa7b66c7a63eef3ce08eeecb0f58ed9f3ac822bbedb30919051a8907410560c2b0515878ac15161e8b0ac585e2c3b5615bb0a7d87bec1316163b047dad364178616130f098b7b466b69cd90fd0a1d642a9d9cd984d7874343dda8a590437b1d642f9db4d9c46c8f71cd042286d0f0a82c44d6820cc504a78553cd0764c3b0509858f45ba588d9e06c82f3c2d9e15cf0588b83663c2aa0d98406afe4381b3286d0b098784c5bda335b43ac87e849c568a594bac87b7c125ecd910faf65d662f9ee759866287854d681c7598662a70430eb314f92bd58f8cb76b3770b143676d6615128a90cdace31c5f8e2439b127772d66172a4a3ac5acc2e5418c6520126e274d66142a169939df78d662f762aad398070d663ac6092cc1acc30043d9217710478831744776426f0bbb735663bb61fdb05458762c18761d7b2dcd85eec10e6164305719f69c11f9d9598bce85ef51fd208730ebd82dec2ef61f7b054587a2c2b161d8b040d8546c11b615bb05b582fac3db60a7b0fad829ac2c261e130afc82d8c11c616e31d0e85e8c3a061503602c87ee4158a8a590b88a496314b3087d0559877f42ee6dd10c92cc20042d92153d3dad978ac2aa6af196934827b57212a0990af4821143a3a08390a7887bc413e209810fcaa86643c6a1d652cad87be4118e17fb0b13bcc643d920ab30f8a83254145e739b0b37701662d92a599056785b3c3e9e0bcf0ae78253c2fee0ccf055b8595c139e1eed06628b8cc3a52dc49062e87e849a3e1d6520bf7ae661546a5993cdb9ef7cb7be1f4f05e78573c129e17f70667833147d8217e7040b8305c3bf608070f0385c1c108e160711de922b47bb2f708d2cccb4ed48e1c599c4ccac6641786291d0add82a2c3af608730571a89a313331f9d26e3aa0636333179d718cb49a43dbafe98d0ccc7d943a7217a4c0ccc7c3cc56dfe99840085b24f3b6201b05098a474966e0b63057185b8c743a087306118780c2c4616030481875ec16f6177b047d82a2c3d16158b0bc58792c2cd608db0eed8212c17d60a9b0f6d829ec3eb61e2b0bde8554c13da1d293dad877d43a3a15e90f78827c43aa209810e8285c142b0a2c0f0550b54643f42af19468ca3c65413297195c8482f3b41330c010f64826443b220bd70b768203418ba27cad78cc273c158aee08c78cc30043d920a4104d4b94632e3387190f878247d9d521f4ec38cfcc643a9e0acf0b6785fdc199e1eed0406831749d9df319e98c83174c56dd3198562b9aa58d51e3198b6487e8c743ae5e9628c85d543eaa0873047d85e2c3c56b4a8c68cc21f415661dfd6e88754662fca161505a779466156e0ac56b3471467443289190bde974ec3bb63ef3047e82a2cf45eb618c48ce4464603a161347f49a403223308015b0ca3fa42c7a0c2b051587a2c2b161d4b05b5858ec11fa1643710c879136c33080104398c87416f61f7b047d8290c2c861e8b0ec585e2c3a960b6b0aad87bec3f361e2b0f22b32a5c43316210518688662d92) (ReplayFast.packedGroup 6 0x1d8705c3877ec140e1e070bf385a5c3b4e0a970f0aa94943ddaf924d292c75dde40a3ec143027e49610fa5b7f1c04825347a826a6b0459724963d920ab37f628237419ba0add0b2f820fc3c7e09730b4cba09419be1eed0f0aa90452f72cdc505978332587828624cb12c5f9c3bf60867050bb0d630c4b0c01043e8e2e43d1217ef72128577d784a0a710468be09412821dfb0b0387a9c3c0e0c171f60adc13784b0ac504e782ebc2eca1555061c85b8c6dda1779132887fe43c69e4258f96abc642ecac0c505d77e096180215fb0673884ac1281e825c21cbc8142bbe16ed0f0ab8093604b0c012e0d8baec1299e0258b6487b74177aaf190406b77150d2217ef0bb2aef14165e33417882856ec2f7609c90eaa82a2c3b163a5b0b8d97463778b0c010662b1a4414e215310fa8825042bf676cf043e8578c17f617fb04b38245c18da08c304f177716717209890f4397b041539cdc58f438761deb8b1dfb0503857ec2fce1da774086971618021ec91abda6714128232917408667162bf6dc010efdb2716150e1e8778e2c28241591b1c58600857ec3cce3c22f0e2c57ec79821dfb5ae0607162a620a6cff62c7b241566e545048f82a7c2b3e16a90f39855cc2d321e157d6287bb42dda1d1f790285c7bf58b0c014c62833243d0e09870ec382e1c3bf617fb05038781c2bf617e70e8b8769c152eb4c50ac0bdd142d6a3ec10aa6956ec19660af505296d3161802087d04a087834149a094d0f418200c15860cc37448663163d1209890b77bdd14158a0cc50fa7828bc155e176561e0b0316187215551b768a4742ef21e350add825643ff20a8b61387dd161802087d7ea285834101a171f79028747da68a09410afd8581c3bf61e070f538305de68b08031f608f503a68b087d1690b111411a20a8310b8829c3fa8b0c0146a2877ec2bf617e704a08fb045a418d45860087a9d2a0a094d146682503ca8b0c010f64821f42d328e450fda821d414ea9e45052687a9c2b4e83850efd8201c196a178706738221c18e21fa90b0c82a2415399e458f7685bb4173ef2050fcf63917848af484fb22c7ef5c6b217dd0f098584c92121fa318486191615161e8b1d2d8766c18b61cfb05ca85d34d3518a458f6485c1c110e1dfb040385e1c2b0e3286e122faa15030acc457622b976415460bcef622c7b7df20a0acee622c7ee5c8e2c04505c6820343c1a158d7c22a6a13888b08d12b6f829c3f08b08010befb41142a82fa850b1087855070a34c70b71821bba08b0c01448282505830a15fae022c30043d92087d0559a8e143aca63d341c2b8e143dda0a4d0f41873d5120a0cc90f43877ec2bf61d070bc382d1c19ce09410fd4824c42f420ac30401856e41926f630f1c2c7b7cdfa5a385c6c2b3613870bd1d9053860e163d921ea70ed3b76163bf60a070bc38761c650dcd858f0aafe431b0b0801043e82acc11260c930f6f87bb5c30a15410e7abea14149a9c5104908769c115e0a076f028761c19de1e153cbd78617120a809160c2c785468918185860083335e40a9a850bef820342ddad9050efd82a1c3d0e1ea70f0a9e5ec15920a4d0fe082823f50b080104c08bec42dc19a858f0a9bf4bd50b0c01043e82acc3d461cfd452c83335e40a1ddf040685bb4fcde1dfb0f4382a9c3d4e0a4d0f0a82b243f8216f4fa42c21f41566c4850f51a2965e40a531ee242c21f415668f050f898224dfe0a1edf0f76830043c2a1f334b8285c5c129a154d0efd8783439ea6ff4ff82c3335e40a17df04069593c2ddab9050f5363c163c2a63d359826dc167a8272c104a665c163d921ea70ad38769c6af61dfb04038281c40f6178704438761c2f622db30fd46cc1610fabf913960afe4573b23eef342999ed43d0e1f930efd95ab42e3ab9c0e682c5d446ce18d05840a83154f8360ac8ea82c77ed01219505860085c1c3d4e0a7105e082933f20b0a153a3f6e4163bf6d9058bd387d3496bde9058400b0f0464f639f8c482c7a25b6b1f1058b648c07466820a630e94856ec17ba09510545a8f04cbd5de05e1e0859642ef1ee0584f1831b35c0b34ad0fa38331c158e1dfb04038281c2f0e08870ec3883030c0b177726f88eeecac9dda05843e87ff43bee17df6502c2b15a6b18a058bcebe013e40b0ccd6f186c8161916098b05c582a2c2b16178b49dc608162fce16c70600821f43df27b1f04fc6b0161916098b05c582a2c2b16178b0add85dec1276c838e202c546c6de6171afc02e3905447282396f7c8fbcc603a1fbd0bde828f464f6c1f948fca296503f2d1f90fdca8fe4158a0aa37bfc85c44fe36161305b1a8263eff3af190b88a9fe43e1e091f41fc69fe61802087d71fca0fe43f6a087505cf87e7c15dacbf98b268569c94be0807054c82b446ce1e3f9d0fc8283b47f317113defa0d6307f3af1972fc8567c2e3e16150b8882a8d6d52664f0b7787d948736b1990557797e62e2216150551ae4242d9225bb171982a2c3a52151b0bf4831758d52a5692986747e78ef2e1f8c8fcce06c9635e1f98aa7a87e613bac598e0fcd8afcae8d81f98b64878f526f21d28ef7ce30e514b2a6f94b7cb1de42cae094f055b85fdd4ef196f98fdc82b15e5f1a6f98600821f43f6a0875063a8575c2aee091f0b2f82e7dbef21e2ef97cf4be43caed0f8e97cc300410fa94f90bcc87e6410b2168f0b8882a8c2c2a16d10b7c9b944198e1f3504038221c7bb194f9ffbc9fc6c4036d3790f098584c136e08e3647c87ef413ba8778e47cc776d90320a8b05d189be3a1f30b2f0517822bc2d6e080f69bca4ce3fef397790447a29e3bef30cc50b6887bb5aef21711055185934db1efbb8ebbcf1de4199d9779d3bc8215d14f1a7798662b75e38ef326bb52cc61de62f7a609b0f0582dec11f61e8b0bc585aec3c561ee375ccb6563a6f399d9185d64de62d9209c90434992fda4d183798eed9ab754031bd7985f4b0ee3baf30801453c826642b321d9905878763c3f1e0a4f0547ba9e532f21fb93fa385a649606165d781c665e617eefe410bbc87e843baa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4d58f6485a542e6a08b5706a82ca410d216550fb4833a4101e76f34ef285db42d1de0d5cb32875b416da176d04c785a3daaaa1dc56a4a829542a1e8b550efd87a1c2e2e0cc905648283c2c121525061c855542e661e350b298546c72a217a4c5aac7b24156617870f2385a5c3f5214f30e988283c3e7a0c390aaa878643c6a16090a8da35561516f5558675877adb6e1d5558f648783d938a1dfb0bc3a82543f52150f0e988283c18e2b3150f838203c2ff6745b0b438282322ab17190476b91c470b60c8b04c582e2c1516158b0bc5856ec2ef6093b7b2ac584c3c26335b05076595612aa09350a9a82c442e62bb95041a8907410560c2b0515858ac3c560a8b0f458562c3b16178b0ed5859ac3dd615bb05b582fac13160aeb0b1d829ac11f6af95642a877157e2a16c50a87be15508ab0c3905077e156100208f92e3e826949c561e217d42721563d921e0f64e2adc543bf615f90bc3b4a543f521cf3056a821cc2a1e0a0f061c88c7b5f2b1ec90594bdc543c1eb71504078334459e20a710eb68f71c2dda098eddcac7b25232aa5950594bdc543c1e8d95040787a543c6a93958a8d8746c16360a8b0f458562c1916086b0675879ac13d617ab5b8a6365619a22cf105388f7643ada16ed38af696563d9296650eb682db4131ed19564e2877ec2f0e1fa90e9883064780e0c70e8caefc55432991958fb6b2c553fb1a1958f64a59943ada0b6d04c7a0a54164a17250429854cda52a1dfb0b8387a1c18e20cc9040c8bd043f0e08470bfd8201c164e0ae70fb3827542bda080d0e9e83273a52b1ec9055985e1c2d2e4a6b0fd460a563d920a2736f58589bb92b0ce50bb28783c2a1e0b117b8ab5255692b09355f8a752563d920ab3504a877ec3d0e0a270664832243f521f87052385fec3c0e09270acb859942a660cd320df85c93412b1ec90bc38789d694a1fa8df8ac7b2415aaadc10fd48214c2f0e7b1b0b927dc5610128d04db8ac20042cb21779385e853e413020b410ea0ae854120a1ec5061c877e3562ba4310a8772c563eda327b5db87cc562da21f04d98ac5554187238ecc98ac59643d2a1624d18ac3334d3d6080f053187a54142667351a0e878d35a2b0ac5570273456b0361e12c68aca1b42dca8c09049da545672aa2d3af28ac7c2c19a608b2e28ac21f415661dfd05fe85ff42d461ea304d18568c146e16370b7b87e3c193e1cfd0f7e8ed4d1a3181158be08c1b3fc2b9615770a85ef47cb6d614f70ac776c59a60a8b0ebd85becac3e0872eb0ae98542d919615863182774a489a6158fde85ef42bba226cfd0acfb04d681ba158b2c87f13b42b291d0557668562bba225af50ad58fc1801aa158aaa9cc33942b1ed304c4833242d3a5ec10f43648562d9217e9046a82ef43bba0872fe0ac76757fb1bc158f6487435982aa815560ac32a54949cc158f64822a54949f415f10c82003682b0c010bf38305c3bf61e070f538581c567a0a4cdc0ac76547665d8158b64b75941392f104d40ac7b242d32eb250594821a53bcacfe5452c8785410fa63d357f285954198a0cd14372b2f935fcb08af59dc73f96199a84397902a8f943c2a63d363f283315f7c9c7e58457a836503c1fbe5843e8595419a2c5e50b7685f7d97cb3ec15fc8ae764cf6a160d2ecd8560c1005a3e58f0a8777c2e5e16ed0662833458bc99de58b6485fe47de6301d61e0874a5880af3650f0ab759514b2a9e4e2f2c29c4110e08070ac382b2419921e8959ec6a7961802087d0af1a3b943f6a0c75057ea7914173edb6505688269c2ff60c670b0b874b42a5a1fdd0eb163b9795ca1fb90562a1b946bc2c6e576229e1fb8dcb0ad13b0061b9610fa0ab304498324c3dbe0ad10f76a739395cb087d0559add9415a21eed647287c4c11260c93054982f3dd1caf4e54e72ddbcd67b226c10ff887835aa09f4e58b5a854d42e66a431043782a5c183e1e07061c82e1dbc0a797b06777a39619ca17654de8723961802cdc5520882b24199217b10ff885a84128215fb0b03877ec3c0e1ea7060b8fb04129a3d4122609cd7b6ecb1edf056798f4c7d8264ff39a9855bcdf968b650af776d961802087d0fda821d53c8a0a4cc5b2c7a54af69f3658600821f42f321f99062c8213c3c9e1e156ab285a3dbacbf20505318cd043dbaa2390add876ed0c8a0bbceab2c7bb415a2d9650bfb82b1414e21cf92d288221bb2cb1ec97238b799414e276f30b838321cdea61f690efd8281c3c1e1697065387a5419ca4760ef32c20042a6aa43105078543c523a17550bb2830e51d4996658600821f5494a1e410bcc87e6418b20c57045b87c3c2f1e084f0f2782e042dfa1699563285a3cf3d616ed0f0abf197294a080d0b7ab64143bf60aa6d632c33343ddabfa56a32878559949d4658f6487855b0ca17f70562873e43e8edd85056376197c8e27353250f8543c131e17656ad2856ec15161d9b04ad82d34141e16e3061ca0e937f4b1e1566528fbcc603ac3c14522b6694131e0aa30bfbb91c5734ad5a50add876ec15161e8b0ecd8256c2a561cfb05a6bf6942a6aa43105078543c2dc60c390bb2a0e96872ae904fed2c31c414e21ed105c893d3418c60b9504ee91fd4d6020bf2ead2c784c3f461e130b098318c19c61f63190e6e697a94a16c8ecd2e5294101ae1a50bfb82b1439f20a710fa3878b43bf64b5ef0d2c2005c8e2faa50a9aa90c4141e150f148e85d94187215554752c56edd20a36ed0bbc878d4151616210ffc875ac1089faa58538878b4141e4b5f148e877ec2b760a870f4382a2c15920cc91c5c833ac3bd60a090b048543c3b8a1765061c85555b6e1cca5840783315148a3dd8da52c322414c9d4a5fb2297803294b080d41c282933494b0c010f64bac9418821e9104c8876442c6e1d370b4cb7c943dda17b10b838221c3bf608070bf38569c7d82b705043e77c963baef20505eb85bb42f6217070443877ec100e1e670bf38569cac9e087d0406829342cda1e831aa87ac9618021ec964928590416e2177104d4856a42dee1df70b4c85d243d0e) (ReplayFast.packedGroup 6 0xc9ce4c6ec815cd1a47f50434a0e152cca1e4d0551ab433831bda8d0439875ec151615bb0f098584c3b460b637d4682ef4147aa68d0fcfb9a37ab4aad50d346c33b418da288b05267ea362dba1eed614676a37f91a0a8b0add8784c2c261da306718782c3f3e0bbd0b6e833b5851b0a4d102d824b3f91b16c904158326c3b36095b061d875ec2df60b4d4c46b22343f3e163d06719b99c177a15ad0aee8750c434d988d8ecebbf64fe362dece446c33b4149a94a504d38769c10d217fb05038e96c18ce1d8705de8e71c2dba152cf786c7b24199a843967faab015bc621edd6c0abf054177a1e2f7286828f5bb8aad0d046282a8c3c9a1ea70ad3a0e143bf608070594859543a4e0ce70b4b8229c193a380904da8234c13a9ad0d86678e16d48e18d0d8e9e8234c1939b50d85c4a10341622e50d8f64b78352cca0b290b94822a419520869064ca77941802087d7086aa0543f6a08754a06784361802087d0bcc82164101e0cc546ca77836100216c90b3885cdc10ee1e77047b82bdc13ee0b010fe485a65f41ae0d94d067e83614c69ff5706c82ddb341b0b772824941b45f4217a30431856ec11fad40d228482a2c3ec60bbd0aa5821ac3ad6095b0f66857e42b5a17ad0ba1b9fa41861d40d8b1e91423281b9e450f178331419a2c384c206c7b24172e1f290588a5993301b0c994ef27a0362d92bd790e9472037e82a08f8c406c3004159237bb0f438761c39ea1dfb0503857ec3b4e09410506825333feb1f2d33467bfd63f7aaa710bde73fd72fea241cc7fac27742bbab7f58439823543a5197f58415828ac3c560a8b0ac585e2c2b76163b047dbced3d7eb0c0119f8821f397eb09590fd185de4182615850a8264fd611c6178505c2823f412b215051bfc85de3bbeb16c90aaa830e5f16ad1f505458322c3ad60ceb0ef5875edeaaa16c57c2a85eac2b160b1b0f1a87654172a1d29043987ba415c61e44e8fac76ac2a3615bb5a5a85de383eb1da30609607d7ddea176d450282c454eeabc14f77ae465539eaa6f57d7a82db43ebe17df062e82c456c21a6f5cd7a85f7c16dafaf5c50282c45b5eb165d540a66bd6162282f50b2eaf0543ada0b6d0fafa904414e2c6e50f2e823454b8982f5c50282db42a5eb3150ad7673d7e9ea1edf55ba82c443cbacd90fa7ac21f415660aed4fba87c4c1126c7755fba85fe42da20b11476c87974e8b629610f838221c2ff608070ea382f1c112ebdd90b99822d44e7dbf758457acc5410dd9f758588b5dd3deeb1659598a9cc343bf20b5543f4821cbaeeb42bf7d0a65dd63d2a9395398669dd62b3aa238e3bac7b1c138e1dfb040385c1c3ff648ad18c06add6125eb31504d762dd63aaa730cf9bac334459e20a70e9bac300410fa1e410bcc87e6410b20c590b9b85c3c191e0b8f04278593c3c9e0b810f2eb55d7766a169972bae45d43aca0ce50bb28783c2a1e0b117b8aad255412a1dfb0f4385c5c1992717b4a5a645d63d92173105c4878556d6a89b504c7bded41622c6750594821a55b6a080f658aa77942eda168f43b8b1b938ceba475753a85a3c2eda9665240d9cfabd4eb1ec90576b4ed5052a080f0507b2ad412aafc754522b27152e6a0c70fe3ac7715692a17250a878214c1872d2950efd87a1d156a0cc90ed5858251aa9a4758b4a822d4126abfb5658aa59942dda176d0b47b55543b8a0a55403a877ec3d0e171705648549419658075d04aa2d542a1dbfb58407a29151f6a168f0bb6a7f652cc98fb585768b763ef6b0835120e820ac1456162b05458562c3b161dab0b3587bac2b76098b0575829ad276a84b4f9dac5db59a2a317ee9dafdcd5e62993b58f6482ca55b6a080f19a0adc542d1e1e0f056882024ede5adb58559833454e6a1655059a87c143b8e0bc70efd85fec3a4e09870f8b822cc2e160b1106648219413a989b585b6ac8157d6a241d0415828ac3c560a8b0ac585e2df871beb58f6482c4576e296650594821a51b2a9de504076dad62a6a173506628283c101ecab504c782db42dc6317f0588b2c550daa9664e55aee2d509698ab58f438289c2e2ec9c5066485c943b8a16090429a52d42a1e1555061cbd5542ef20a8b0a8d856ed696b1e3505caa78d3296b1ec90559b9454191258acc25ac2c44943df8b5861ca1753716b9f35041a8907410560a2b0b1582a2c2b161d8b0ed5859ac3dd6098b0575829ad6e2a0b117b8a8783b3e6b0b11658aa1b535e6b179d4f38b84d5d669f7358f648771d338297358efd874c49b19a7358b2aa43843b8e740b05e36ecd63c2a16996e4ab38d3d66ba5350400a4cd45a765409047c87964a845933586458262c17160a8b0ac585e2c2a3614fb0bbd824ec3c6a1f5504398277418c60c1305f98238cc111a53585caa78d42ef254090b1c8262c1716158b0bc585dec12760873047e82b8c3f469670f09ac76ac3f560a8b0ec58322c105617cb6b38678d612b21e051d0e8304b9c6b0b894b2a82c4522aa90350a8c85f54106a241d0415830ac1456162b0f1582a2c3d16158b0ec585e2c3b56166b0f75856ec3a960b6b04c582bac2c760a6b047db50d5ee2a1e0f5b8a8203c198aaf94ea1ae20d43b8ab71564e2857e43bf6a0950a878283c18723a11047cbd054108988358f07b52542a1e845542ea640d7232ac4d5436aa59943ada0b6d0bb68263c2d1eebd5414ab55542e4a0b250e99826d42e4e08a70653877ec100e0a070bc38561c190e45eaf5eac5b243d920cc505078203da3aa1dfb0bc3a82543f52150f0b74acc541872155542ea874a43b2a1e350a8d82c6c1516158b0645833ac3bd617ab58ea6175610560c2b051582a2c3d16158b0ed582fac13160aeb58eac5b15f0a9d1d58f43b271419921dc56a4a858242a1e0c390aaabd55415161dab0a8d85de43c6a095905ca87fe43b2a1e051d0ea0dc30dab1ec90594821a5ee2a1e0f6e6a83314141e080f598aaac5365ab08010ebd85dec99ee0a8b0ac582fc43b56098b2ef5773571b2a080f4ef285db42d1ec6e50b838321c3bf60a070b4b8329c7811)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e070eed828ac2bf6178705c3bbfd5125a43bf0f6fb076419de9f6d060f607b61802a47143f882f0c10461623061d858ecba761e5d333782a2c2b160a3d267f85c5c192e0a970eed828ac3bf60a070f03bbfd43b4e0b870f6f82b25f04a1eed0fe08553385db1fa12abd87ee548e20bc30f2e97d1bd9db0b1140766b3b7fc82c4ed6a76bd3b67de68439453c753b62cbac5cd643c83335ca19c4ededb68a9ed7f71f8ed8b0a82a8d91da558d062e8fbbb51db1d116476c74350b5988ed8f4c8215c3e6e0b0f04478763c3f1e0a4f7fb6603b63c2aa36cffb6c78543cba905151b667db61876163b05458562c2cd6151b063585deddee9976dc916b25c4857ee810e3b6c5c5deb8a0c96fdb6c776d42da8438edb6f14b55a5a286cf5b6c5acc11aa550ce5b6c5b243c6a08250fe28764c3be2b7f4f1b6c5e751a29a36d8f2e9b4ac9cfd836d8b35a75b43cd5bd6d8f75827ad3adb0a8b0f45830ec3af61dbb1fa97d5b61456bb59180e755b62a9a094d0a7aae8b34adb0c5d49749593b0adb179d78b8bc4b42b160a2b048d8276c2ef6f92d6136b6ab52e59d16de0b6878d474da9774d0b6cc9c450d9c16d85aab39b41046162314368c8741876721d6b66739b7272ac72d4e367d9b62dcaaf34db36c238c2c72c80d0f22799b63eaada6cd336c5ad43d6a2960c336c5e75f4db093b4a8a9af1bb4db16596396acb5410e60c6304ee8764cf58a93f50609649b63d2aef750f1ab09b62d92f92d0ede8542c2fd20cd4ce36c2d5528da0a8b0435875ec10e6ef756a16b5b3328db0c4b0ed587badc65aa810c236c7ecc2fae1f770ac78217c187e1ecf0ba2a81b47d82081704038211c3cba6d7ed036f6eb43ada0b6d0bb68277c11be0c010f2e85a65325ae92d5208b3715101a0ad10f53833243fe217b10efd85a84dfe9dbadd5d6824643cba567ed5d6c9c843bb60bdb0bed82a2c3d16158b0645821ac19d60c3b0f35827ac2f56286d0f2e9f7ec16de0ce562d6874bd2f72cd91046f8bab413bdc5ad8f4aadc530b5b1fb90b0a82a8dd35af42cccd6c298cfd4de9ad8f64825743fae08f70ec787c7c18be163f0654831758d59c1ad843ea28b4100615310ff385fed5e99eead843e8578d2c4a0802c756e5fa4bdd208630bd18776c99e20a8b471671ab61712dcad4d5687514175ddaad85aa978ab355b1731056285a65415a1d6d0b7687bb5924a15df066f90fc4cd1a08630531b3564175ddcad848c854643a3217d5041a858d4483a082b0615828ac3c560ac5054587a2c2b16178b0add87bec2c7608fb5056875b42dda1eed0aef8337d159a3dc6d056c300410fa30211690825042bf61dfb0fa387a9d938a38410f7c825343b86ebf4cb96c2c65e25a32ad0ede71cb61876163b0f1d824ec1516158b0ec585e2c3b56166b0f75831ac2dd60b8b5b8a78cb7865a1778d196f2fd411f9c32d8400831e4124209390b70823f41682a2ccd696c30ec2c76093b05458562c2f16174b051582e2cd2d5c52dd238ab01470b5f92dc7fa85b23725b15430f71764b6b8de08fccc96e5c15d25b094d1ea0ae8b3925b8d157c02624b6102a47baf896c262d44e1b12da079874c42a62228d59ec9dbcb825b17070f438c604196a0cc8ef16c33151f699e2dd98ab77d3dc5b0ccd6ff89fa9b9c5b663b7a16638b62d92e2690b64820ac3af616fb1d2d874a5839a0872fd16e04541281ba2d843e83034141a080345168ecb42fcd8a2d8600821f439ea14f519b8648b62b4e4a5f040382a64110ec6e4fe16c7a9c174e1dfb0f03857ec2fce16c774b8630b6110eea14fa16c2a8d8599b42d8eeeb2d63a85b3c3704b5650b62d661ddd0431908043f7a4b374ffa8776c17b60a8b0f458766c18760c5b0ba6823f43c061fccf016dfc6c3dba758d135d8776c17b68379054587a2c1056172b0ecd85d6c18761d7b0b7d8252c18b60cdb0e7da6f343de21775111c66f36100216c904c0a773410e68fe96934874a411aa1e0960e687fa411fa17d105018780d49999dcd843192cdc11fab8cd0f0185e54172a6fcceae6c776d139a0a8b0b1e930038b9b1ec9649282ca410d2980cece6c937c6ee214f504fc96d942a9989cd8eed98c3415161de305018766c169a304ee0e6c2354ac7581cd8ebd823ec1516178b0f2585d2c3bb61e2b0bde87ef42bbae80ceb66c27743b26cb58f366c546c3e360a8b0bc5820ec4b75bacd8f5382e9c3bf61e070afda0813959b273b0b6462b36d5da1de304318defc10e6163d2b1d68b3617261624e166c2b1418ba3eef2ac6b19c3b99b16c90f6b879dc3a51accd8abbb1333999b0c010f64823c42cba17b70b4cb2853c99b15fd6c66693362e9a1fcce266c575c2cbeef4d06676e33613ba3e26ec66c300410fa0875063a829d42bae165f04af85d7c15fafd4cf066c907414561e2b0ac585e2c2c7608fb19ad826dbde9b1d117da66bd362bc60967048b91adbee9b15bb7d1c8584dab4a609b05bd87a2c3db65c66fda6c300410fa15b50fda821d418ea0a750f6b879dc111e095f0baf82bf42bfafd4d0ea287abbfa9b1e150b2e85a641566894d0eb682db42eda1f9f05cf82935294a1ea704d382b443bf617fb067385a5c18ce8d0d0a7987f742a59894dcdc682f0ce6a609ef5426a71343f3e964d0666942f5f0a20a030ef18776c645e0a8b0b1e82d54187616fb229d65936173e1ec90559879343d4e09a70ed3a0e143bf617fb050385a5cfc8e0c670e8b8761c192e380905648e71c196608e9052985fcc2e599c4d8f2687a9c3b4e1dfb05038799c19ce1e170b4b8761c192e8d0d1c048332411661f1d0af185bb5dc09a84d8bea828d4483a0c2b051587a2c2b160beb0b1d8a1b4199e0ac50f2687a9c3b4e0ba70efd8281c3c0e16970ec38325c2d8e38090664822cc3df216090b29820e42f499b8df78682e7d3b1a241d18bf820ac14561e2b05458562c2f1615bb0b1d823ec3c26335b0f57676375b1a3ef356a86b6361566c18d0e79827743f7a0bbd0ece828f5931a1f9f0676829343d4e1dfb067385a5cef22) (ReplayFast.packedGroup 6 0x166ece3ec3395deeaa87cd63ec5cc42d92f07d660a85a652f72286d0517830edeada0a8b0e948546c968e8b75521885bbb50fb1ec55d0a721f7a23a9c5cc43ec5c442a9df07d843e82acc3bfa0bfd0bfe85a8c3d4609a30ad185dcc3ee60a370b1b82bdc2dee1f8f064f8797c3fbe093f0e7e87bf5677a1d6d05b685db476a61ddf056f855142e8a3dbd0b888573b677b3d6d415e8743413a6c5bd450282f0d8a2a0ccd56de85c45c6da15ced6dee36f42c2af5bcc6dec5e758eb9f5bd8fdcabb74158ac0dd0aceaa3743bbdc5bd8f0a879742e62c5150b4c82c45b5ea0ccd05e1bfaf43f720ac56502884243bbe668d0f7cacb7487e1febd8ae7b1d75f6da286d0b119306df0a20c3b0b1d85cbc1516158b05318216c2b7614fb0bcd8284c2e9a17af755ece875685a1ddd24d462af768724df0f95ee28c43d6aa430e95ec7ee5b6d992bd846aa48542eaa1ee3191760af6123215190e8c85f54106a94bd04eb825dc3c3e0c5f0f2f8757dd9d994bdda9e87ee5c17ab73d043b8907410560a2b0f1582a2c2b16178b0add858ec11f6286d485ef10e4155de0bd847b8907410560a2b0f1582a2c2b16178b0add858ec11f6286d621c82ebb6e7b9b3d0e9b827dc3bee241d05158562c2c76286d67faab4f3367bcd3d120e820ac14561e2b05458562c2f1615bb0b1d823ec50dacff518bf8784d887215577066ab4f62cbaf6d8e69ec59c4172e0af776766d4f7b27a167105cb821dc11ee0af704fb832dc142af42cec9ec7b24483a082b0615828ac3c560a8b0f458562c2f1615bb0f7d858ec11f68a3d056b829dc153e159f045487d3c142a0ac50e88be8f4178676bb0f2ea2b35b53a171efd1ef3fd47b8e301d0e8f85c7c145e86716f16628f7447a0c370e7b820fc3c7ea8ed04e7688f63a1a0b11060087b243c2ae43d4c1e82dc42ee216f7055b82d2415460ac50f2e991fbc87b1d3705e782a8c3cba793b6d02a2b359fe9983d860087b25c07a1e9104c8858dc3b021f29406e8595bc07befdd67faa2b3417861e5d51b68573d940a1ddef7eee29642cbac8ed7b6c63f77afba179d5beec2c45f699d7dd8588b1d743f7216150e86aef75140aacccddeec300410fa0bc3576e87ed410ea165f04af85d7c2f021f81057e857f4158aaccd062e87b243c9a1ea704d38569c3b4e0ba70efd85fec100e0a070f0385e1c168e16970ea38221c192e16c711de8e024695a1ef90659b80b4de760b9f0f7698d7c18e21fd9040c828643c4a08532aad85ee35dbb1ec96e6e87975cdba083f0f1f832a53559e6ddde6e83335285ae2dd7c7682b142d32ca051ad88777cc8121ef92346acb763bb608390545b4ea3c5bb087d055987c4c11260c93760e6f376f276ce2cee6ec21f41566e02d452ca16b43e2608930eb987b7c47fe0ac50f76ab9a42e2e08970efd8201c2bf6178746166a3762dda564f0f538569c94be1dfb040382a659a0ab1c4e06ec7cb51d5980dd8f2ebfd76158a169905d8ad0e42e0e1f0704438d20415921dfb0bfd8201c2d0e0897708871d7618021ec97d2e82f0d34bac92d0e868a1b410461623061d858ecba760a8b0ac5828f42cd6151b0eed828ac18d6177b0b2ebbfd514b2f95d68ae8310417521d370f0a93f6c968eb15d67007e57618021ec90b20856a43beea2c10f0a944ed999ab15d8672bbdd3a2bb0c01043eb05743f6ae4cce0aec21f415661e15672e87c4c11260c930eb9a0fb39cbb1ec90559bfdb419ba1699650a9ee1c9fb6508743ce85fbbf4bb1d0d4502b297534bb165705e78333dfc39ca5d8f64bf90589dae25d0f94879752cc9e25d8f64bf1742e521e5d75927f1763d921e5d560aab3b338bb1ec9055985ea415ae0a77048f82a7c2b3e08a90b54855cd3b3a1f4f64968785416221d0d0f2ebc17417869b9d7f627c1763a1a1e5d7dce8747db73aa4a5143685a641876163b2e9d93f6c1516158b051ea0db42a360c6b0bbd98da4ec0e4b470b77a1e76df96ef74fdcec7b75f6da1fbcedcefae75373bc4ed7f207ae7650da7b41061d858ecba76343305458562ceb821e4b0ba58776c1456177b2d33ba0333b3b1fb90b0a8743415461711674ea281418bae02d0e8f9fc6dcd9a0ac50f76a0675cd3a094d0b8f8c2ec17b6d5cd0f458277439f68b590517878342c1ad9ccc0ced993d759afc2d055785bbc145eaa150b3773a763cba969d3f8da88e5b42a8a78cb4ee9a74ed75e69d8676b55b34d3b0ccd4a16a6a75f53b0ac50b4cb6a762ddaa0accd4ec5c7cbdd299ad66ac82abb153b0c01043e879042f321f99042c8316418ae08b70f8785e3c109e1e4f05c082c45ba3a1d0d0562adc75140a0bc3057c87d1c198e1dfb040385e1c2d2e0887045388ef413a616151c04831743d92e02d0b4787bb47bb2c6e506388203c3f520a190e98a0664136a098f0b4abf8536e3b0a150b4c873e43e8e0cc70563877ec100e0a070bc38221c3b0eb31d052e88303163b0aa30f2eab453663b1eed0b7685a3cf3d6098f2f74a50b5335acd590507774762fee16990f0ab4dd417861e5d4a8ead4762ecad51db9a98543b2a3b16c90f2eb95d450da0c3b0b1d974ec1516158b0a8d8776c1456177b0fdeadfa53429d11d8aa2875142e8a0a0f05c4874353c39fe1d8ae782adc139eff6ccf0ec2c442aae1e15530ea5875ac3a086f6d0e758762cbeca1ccb0ec7b242b52ca1cd30ec29dc123e159f0f0a82abdb43bca1d041f9e6ddd35a09cee50ec785410deaccd060087b25383a0b710bb885bdc156e16990f2ead0e416919c1d8bd7bfdb3d83b09d30f0ab0bb507da0bcf0e868797415461f33267f85c5c192e0a970efd8281c3c0e15fb0bc38769c170e892d21df82b2419de0c1f0a7882d950fdab7ed0bde87ef42bba09dd0f6eb2b343dbe65870bef6dfb63bb60a8b0b7db6814f276561f771661fb7e9da17bd0fdeb53b52bd2439b05458546c2b7616130f05821cc3dbaa7397ba6a2dd5039983ed8fdca07b43a1aaced0f2e82f0c50da1d7904118588c3e664cff061d858ec2e2e0a9705458562c3bf6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97238e7a82004180216c9043e82acc16221e156f4187c4c112609f70eafbb88dc38a1d2904a0820ac14560a210a98828341516158b04a6876ac13160bc3055182604179e5c7d041c8e7d3ca47087d0559878541622a9230aa687c4c1126ee22f491c785552470b116f417248e1622de8305e782a8cf275d123db36a8cb32247080d043e82acd6c461f13044982c443c2a0a4d7711c769d245a0a070b5a8325c2e65b623f83ea688c915a15fb0b03877ec3c0e1ea7060b8fb0418999a23f83ea8db4196a976ce511c300410fa15b50fda821d418ea1ed70f3b8223c2c3e0a5f05afbb08c1632b7dcf611fa60d1fba1d6d05b685db43f3e0b9f5beea108c2dcaf82306676108f3046f8238b8882a8c158acbf8cc11c333dba060c5d0bcea19b5c26a9e7178b8bc4b42b160a2b0e958286c16361ebb0bbdb2f0c2f0e1f870efd85fec3d4e086704b39f1ada9861fa1051e823e429f21dbd706185b743c5e16d10a9672f0e3d92c1c35ae187ea42dd21d316e66857742de21dbd051e829b43cce1dfb0433854b4172216d15c0a878bb6b87f07d0568854b410ce0c670b33877ec2ff61e070f638269c2f8e7c6b0f5787e85fa0614f90f1782964198a1655139f7070e2d9216dd0ede828f5958608690e94824f42fd215e90439878d4172a15950f1783314c6be1fa1047c853e41292f0c30ae592b0d5185cac38f6482acc197a1fa90e98829b43cce1dfb0f538219c13ce7c6b061e87e84101608f90a7c874b5c18616d10f177530e14da0c6d0b5882d8d83ea1d2cc261c2c443c2a8e82dc61fc1f42cbe0cdf4bdc82cbb51870801051c858e5b259f0c38fcabadb42be6b92d4b387830fecda095942b6823f43c6a15430f028304b3e870c01043e879043d3217990fcc8216418b21f97062b85cdc116e170f064785e3c3c9e0b810b7ebfe0c2fee1e150e86b4dd41786286d061d828ec2c761e3b054587a2c2b161d8b0b3587bac2a361ddb0add82dac14560c6b0bbd85bad04861d6d05b685db43fc617e304c785a3d1c861e5d058885a65fc86080f0662a810dbc5a165545227f90fbc86ae430f077790fdeea16590f4aa7a0b5c87f07d7b8a9287b1c87f07d0eea87f5419ca17650abc879e43cba1e0f0a8782c442d32f7155a4aa82543bf60a0f0b8387914188a1ed10afc85ec417221704c121fc1f5153a159d058885a656a3a0b110b4ca610df306a443783e92d1ddeead51cd221fc1f4199aa3152cb58783dee2afc64cc21fc1f4101e0cc578219a7ac2d1df0438f6485b447bb28a4505948b3c340871ec969da82ca5e6e9ff838b0aa4e0c101e08c50b88873e43e8e08c70663877ec2ff60807050785e1c178e088711de9457c2d1e176d05c4a2c742dda098f2cb59e7adcefa668cc9c1c7b242e220ac50e7c87d1c198e1dfb040385e1c110e23bd42c1875b416da176d06388263c2d1e1d31637287ea30b078b1d7cc1c5bb43dda098f4cd685a3bd3071d450ba28283da3060c77688e6c60e18baeefce8c1c555dc3059183f83eaa3b3c307887d0f0a821bc3d5ede835b7e8273bbd07f07d51b667a0e3d8acb6cf741c7a55272ae66d0f1a63a0e3d921d0d7d01b980d2c061d6d05b685db411dac0830b38856a43b2e1f37063b82adc2eee1d770ba2be20d4506a2c0f141c20350d21a283f83eaa20d1106f07d0b7285e75c2e2f1717d368a1b5e25a158b0515831ac12360b1b0bbda49b54ada1db6fc41fc1f47d8217e70efd87a1c9be1a883f83ebf40d11074df1289d9316cdda61e950b2cb45b42f6dc0838f6482acde0faa36d0fae8237415ba167304b98577c19bec76d5208ad40c156a16b50662bb40dcd3a08b30f538269c3bf617fb0f0b8319dc606b1c5103d873d42a59e303843e8578de0fa16c304f17f40e2dcaf66d6e81c5e75f4da286cf681fc1f43a461f237756856358359b5038600bc1f5bc061d230f918fb042fce1fe7060b877ec2ff61e0704338259c2c0ec1030b6882345dd5a09410ac6a07138207f07d0fd8854b42a628a2cef01fc1f5cd3a1ea70efd857ed6c058e0386009706cd2bdb603860085a646ec19603effea180bcc07f07d04ae853dd08d98603c476a680bf407f07d04bb8317d46d99a038f64bc1f5640615a926f8923a553f9b2038f64bc1f546da1fd7047b87c7c195209cf05c485d142e62c92505e18a1b42d320c3b0b1d878ec1516158b0ec5859ac3dd6151b0eed831ac2ef616eb6dbe8577d7ffa0ccd4bdc87bb59b8a7487059782b243d2a14f14e3e6fff6e51a0cdeeffec7b25e0fa1545055a85ad553faa36d04ae87f5c11ee1d8f0f8f8317c195209cf05c4b1d742e62c92505e18a1b42c460cc5061d858ec165e0baf05458562d7ada085b0add853ec2f36d5fd066fa66b414c6174d755e8284babfbf07d066687bb59b8ac76d0564832ccf70e14f10b49833952629a9fd8f64821f41566f07d0ad4937c43d0e0b870efd8781c2fce1697054b8fb04c8f652fef77ec7b243f72b6fd04d482b1515f9b6fdd57e8245411ae087705878787c113e09d34d7e82e2525f99afd8bb6babf6154676bad57ec7435e0fa85acc57ec7b25e0fa15a9455e82adb25fb1ec9055985ea4112a0c95056b829dc123e159f04548785590fa159d487e82f0dfcfaa7b9055187d3d48e21d9d660a8e16c1916098b05c582a2c2b16178b0add85dec127690bcc87eef9f4199afe7d4e2e876741622ab7d0517a9df43e9e1731660a82abd02fa171f334697ba5cefb086366ac69df7f6daf8510b4c833142e3edb7d8b768b484101ab024d5bec2005e0fa99ad053185c7d02fa1f4f1669b4af56a1a0823143687b7418760a3b0b1d824ec177a0a8b0f458562c2f16f2bd042d856ec17d61edb0b5d829ec2f36177b05c585bbc14265c670ba685d943c1692bd3bcc8554c93660980c0befc1f5f539fe7d8ea282abb7cfb1d1f0e86b39f43e9e1f113b5d739f62e8a0b11563e85cc5e0facc150f7685a652f72cdc5143682b24145e0c3b0b1d878ec29e2836d5eb6876541516158b0ec58546c18d6177b0b75a71f4d70e) (ReplayFast.packedGroup 5 0x1f0f048f8267c2b3e171158c17a84fe0faefe3048a8235c15ae0877053b82c3c3e1e091f044f8267c2b3e15190b8c85f54106a0a35120ea0af410560c2b051582db42eda0a8b0f458562c3a3e1e5d0ed5859ac2b761d4b05b5858ec162297b9051782abd8026eafd0fa77004fdfc608d705878787c133e286d68917bf8e1802087d6f71879043d3217990fcc8216418b21f97062b85cdc116e170f064782e3c2f1e164f0f2782e052b469f43048c854643a3217d5041a8907410560c2b0515878ac15161e8b0ac585e2c2b761efb0b1d823ec3c2a0b11783eaa78c3ada1e5d458e85fdc50dad574d4f1efb8c2feef65505e1879755a2a16ed0f768283c131e168f4566b10e37dc7286d7b2a77b8e18021ec953b182104188208910f488264417520b97042b8335c13ae08370a9b874dc3b021f294ad185cc41622f07d4871a0af4171216990f0a8797561c60bc344718a1b418760a8b0eeda538c3baef85105eb85bb5c50617b0ca71fc1f43dda17b10b8387c1c110e1dfb0bfd8201cf30e16870ac3bc71311c7f07d7fae8595b61c71d0d0f2ea103321c71d6d05b685db417ae1dd7043ebc1f42d321e5d0bd885c1c110e86910efd8201c181a17e70ad3bcd134ec7fb630abb8597d9445fb63f5b18244c2bee163f74917ad8e18021ec905c4b458c16e217710ad48765c3e6e0c770a7b877dd2b46f07d0b4caa58c3ada176d0ebb82c443c2a1e5d05a487a1c3b0e0b870efd8281c3c0e17e70b4b8769c152ef924d4b1e0af43c2a0b110f2ebbbf50985d163843e82acc3c2a9fa30eb9824dc13ee0a4f0f4f8757c147e09fd4ad185cc42d32c66305b685db42fbee5a30f6f7198f057ae2dd0aceba98c179e1d117c317a98e3a1a0b116d7a82f0c50da666f061d85c5c152e0a8b0efd8781c3bb615fb0bc382e1c8f7643bf06778307cdf969f6d0457a3b64198a1edf39dfbe1442fbdf863860082f3c1546666f0b8b8325c152e1dfb05038781c2bf6178705a382b1c170e0cc921df82b243d12fa2ccfd1c5cc5d246095d0feb823dc3b1e1f1f062fa568dab461fb97ad185db416221e5d5c61a130c175e17d5051a8907410560a2b0b1582a2c2b161d8b0ed5859ac3dd6098b0575858ec14d6286d62d6be2d5ff81f5a3c15e879750985d5a3c8c18273b2b47163574c17968e15da0ccd4f5187595924617650672821f4156616990588aa48c3cba089305498b0b4183e16895896b04b42a6a1dfb0f13879933d47a0a305c485a643c2ab6a30489aa48b6d478f23043e82acdc1460b110f2eaa48c3e26089304fb8293c3d3e1d5f70e2bb88dc5460bc30551bf28c179de2a38600b948c129a1cf53dc17f28fe0fa84a30b838221c3bf608070bc38561c112e43bf23dd85ccc183e0cef0b5aa07d30947de2d5336822bc2e66086f0b8b82a5d3c5a1dfb0f038307c2f0e0b8721df7828e147ea922d051c24642a321d196f91828fdd245df23f79187a7dd245ef238b2e87855ee468f23849baa48bee4791234b918293dd245)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xad7043b829dc161e1f0f0f0f8247c113e099f0acf822a54f26e8530fa785c45ddfa159d4ece7a14e17120b110f2e87b241566efe30bd482454112a0c95046b82b5c10ee0a77058787c3c3c3e091f044f8267c2b3e08a95e0a82f0c3c4690fcd3c9fbf8c3ada0b6d0bb685c7c3a3ea6130fa782c441802f07d77f182b5c14ee1f0f048f8567dce260bc342c985d9419ca16ef0b378fb042d321e5d2dbf83024182ecdc50f03833242c0e6b72c2c9f924c18baf07d77f182b5c14ee1f0f048f8567c7d821d23520885f9c102e1dfb04038219c13ce08470f6482acc197aefe30bd482b5c14ee1f0f048f8567c11521e73061eaf24c156af293051785b4454fec1030a98821b56829f293f7f18245411ae087705878787c113e099f7b3682abb7927efe3048a8235c10ee0b0f0f0f8227c133ede2d0557bf40c145de4938b4c829741802f07d77f18245411ae0ad7043b829dc161e1f0f0f0f8247c113e099f0acf8fb059b8a5b7f4bdc8305c19920a2f0f0382abc2c0e9e2d0b77bba0c2d126a250b3779c4fdfc6be13055a85ad4198a0a2f0557a544c10faf07d77f182b5c14ee1f0f048f8567c2eca0ce50b77859bc3cbac76d66e2832cc116616d3062983325745a08030b44ad0532a270a5d783ebbf8c15ae0a77058787c3c3c3e091f04cf8567daada1ea70ed3877ec140e15fb0ec393aec7172166f598a85bbb7c271699783ebbf8c15ae0a770f878247c2b3e1e5d5208a380df6e2d56cd309fbf8c15ae) (ReplayFast.packedGroup 0 0x3bf8dfcfa1e15750985cc43d92f07d77f18245411ae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 86, 97, 99, 106, 113, 123, 128, 145, 153, 174, 193, 201, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 61 ||| pos 64 ||| neg 72 ||| neg 76 ||| pos 87 ||| neg 96 ||| neg 100 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h85, h86, h97, h99, h106, h113, h123, h128, h145, h153, h174, h193, h201, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem Packed34Bank.L0Proof : Packed34Bank.R1.H1 := by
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
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b49 b53 b56 b61 b64 b72 b76 b87 b96 b100 b106 b107 b124


namespace Packed34Bank.L1Data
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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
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

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R1.H2 := by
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
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed34Bank.L2Data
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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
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

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R0.H2 := by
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
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b49


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
