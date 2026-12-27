import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace Packed313Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(35,false,true),(51,true,false),(14,false,false),(0,true,true),(1,true,false),(5,false,true),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(35,false,false),(51,true,false),(14,false,false),(0,true,true),(1,true,false),(5,false,true),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221748859011)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42334217805837) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 119691183188128672001376388)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 48930482233353) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129237069845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 86441664369572614550765582) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428443107331)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 55528894341157) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125905424130181))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628540137479))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125)))))) (.fork (.fork (.fork (.fork (leaf 130303739076749) (leaf 129363770408741611182047396)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 105015105872015))) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 140200686117047) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575905) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430590853123) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 55531042086981) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47833655336967) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 119310502125765) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 44535523139655) (.fork (leaf 131406606491847) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))) (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734814781461) (leaf 64327135158293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704738771141) (leaf 121510330671253))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 65427317907539) (leaf 65426781003799))))) (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622493385) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 142662397308512430458568856) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 140202833862863) (leaf 144476007394360208863641758))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328209031205)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (leaf 65427854876711) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 136905372803303) (leaf 132506789404873)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 1925227) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148706731317236538923385004))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 149916247450678124873580752))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005018599635) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 140204310323383) (.fork (leaf 151729341059218685667492022) (leaf 2039929))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641107641) (leaf 152334099125940578825339064))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4358451)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4292929) (leaf 4243781))) (.fork (leaf 4227401) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4243795) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4342099) (.fork (leaf 4227413) (leaf 4243797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4243805) (leaf 4211043)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4211055) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4292989))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4555175)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473273)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4538823) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4407759))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4456921) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4407799))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 14227767307))) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 98967321215016) (leaf 100066832859176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 13087604776) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 123156577386536) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 16308830248) (.fork (leaf 100067101294636) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 123156845821996)) (.fork (leaf 131952938975276) (.fork (leaf 98967723868206) (leaf 12550783022)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 116562057658446))) (.fork (leaf 123159127523406) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17)))))) (.fork (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 108311090339971) (leaf 90719709601923))) (.fork (leaf 21441483431939) (.fork (leaf 39034206347267) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 91819355463811) (.fork (leaf 40134925950983) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 92919001325703) (leaf 92919001325701)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 80999653353768227677749252) (leaf 95118293049477))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 113811198697607) (.fork (leaf 120294539230241169366663302) (leaf 114910844559497)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 119307280507029) (leaf 119309428007063))) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644171) (leaf 6107389979)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 15944730714125) (leaf 103914386186389))) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 54428308889603))) (.fork (leaf 54428711542787) (.fork (leaf 55528894308389) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125906229469349))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585573977877397636) (leaf 88859811084653856798556166)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 26940786663461) (leaf 22542605918217)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 128104447402149) (leaf 128154696997159993552978084))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 24741897609229) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 131403384971407) (leaf 131404458746023)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 99517816152213)) (.fork (leaf 134702322573477) (.fork (leaf 131781917177864399489368212) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 105015642841255))) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 105015642742935))))) (.fork (.fork (.fork (leaf 135802505322663) (.fork (leaf 132386453901671256282251430) (leaf 35737953558569))) (.fork (leaf 136902151184537) (.fork (leaf 67623924883483) (leaf 1548349)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472861) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 12953575601))) (.fork (leaf 54430456635395) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 137221566992414602499211398))) (.fork (leaf 40136939708425) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 58829174317131) (leaf 44535388921925)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))) (.fork (leaf 44535523156041) (.fork (leaf 132506252353743) (leaf 123709085573265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 102762089264516544363790356)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (leaf 103367511432038389123694614) (.fork (leaf 48934106603593) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 136904298930389)) (.fork (leaf 136904298930329) (.fork (leaf 142662397308512430458568904) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003407855771) (leaf 143871470702081848601313436))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664121374) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 148707174052606756505026764) (leaf 61029808201775))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 132507192074449) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 149916247450678124873580720)) (.fork (leaf 67627683438643) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822))) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825207992) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 16846119099) (leaf 70927023825007)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276505) (.fork (leaf 4358437) (leaf 4309287)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4243755) (leaf 4292909))) (.fork (leaf 4358445) (.fork (leaf 4358455) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))) (.fork (leaf 4292939) (.fork (leaf 4292941) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4276565) (.fork (leaf 4325719) (leaf 4342103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4243811) (leaf 4227429)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4211047))) (.fork (leaf 4276583) (.fork (leaf 4260207) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4505987) (.fork (leaf 4596271) (leaf 4505999)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4538777) (leaf 4571545))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4473269)) (.fork (leaf 4473271) (.fork (leaf 4489663) (leaf 4555199)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4456911) (leaf 4522451))) (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4587993))))) (.fork (.fork (.fork (leaf 4522463) (.fork (leaf 4538847) (leaf 4506083))) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4489709))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4424189)) (.fork (leaf 286731) (.fork (leaf 483339) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 13422362635))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 1138779))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 109960827043856) (leaf 286739))) (.fork (leaf 11274616851) (.fork (leaf 483347) (leaf 548883)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))) (.fork (leaf 745491) (.fork (leaf 942099) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 11274616867)) (.fork (leaf 483363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))) (.fork (leaf 876579) (.fork (leaf 1925283) (leaf 942115))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 11274838056))) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 11275231272) (leaf 11543207980))) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 113261241024556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 11543601196) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 109963377180726) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 876603) (.fork (leaf 942139) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 942147) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 876635) (leaf 942171))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [8, 28] (by decide)), ⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.sepC 16 (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 15] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [40, 46, 58] (by decide)), (m.upC 42 0 [40, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [46, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩, ⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩, ⟨(m.bitC 3 0 0 (by decide)), ⟨(m.bitC 3 0 3 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 1 (by decide)), (m.bitC 14 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 14 0 3 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩, ⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 3 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 1 (by decide))⟩⟩, ⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 24 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 2 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 0 3 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 1 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩, ⟨(m.bitC 40 0 4 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 42 0 2 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 2 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 3 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 2 (by decide))⟩⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 2 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨(m.bitC 34 1 2 (by decide)), ⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩, ⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 41 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 1 (by decide)), (m.bitC 43 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 2 (by decide))⟩⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 0 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩, ⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [2, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 8] (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 8] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩, ⟨(m.upC 12 0 [8, 4] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩, ⟨(m.upC 14 0 [15, 12, 10] (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [27, 63] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩⟩, ⟨(m.upC 59 0 [58, 57, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 59 1 [58, 57, 43] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.upC 60 1 [44, 28] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 37 0 2 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 38 0 2 (by decide))⟩⟩, ⟨(m.bitC 41 0 2 (by decide)), ⟨(m.bitC 42 0 3 (by decide)), (m.bitC 42 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 46 0 0 (by decide))⟩, ⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 49 0 2 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩, ⟨(m.bitC 50 0 2 (by decide)), ⟨(m.bitC 54 0 1 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 3 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 6 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 1 2 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 11 1 5 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 24 1 1 (by decide)), (m.bitC 25 1 2 (by decide))⟩, ⟨(m.bitC 26 1 2 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩, ⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 43 1 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 3 (by decide)), ⟨(m.bitC 46 1 4 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 51 1 3 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 59 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 32 0 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩, ⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xf9a079a81cd43668166b019a0e9a834d014d70c9a049a804d078d60e3406350d1a051af011a0e1a830d010d6083400350fea07eae07d41bd505ea01eac3ba81baa05d419d5f04ea00ea87b503b5606d41ad5056a016ae1cd40cd5026a046ac01a83eaa0f540755e1b540b5501aa0eaac1aa80aaa19540955c02a83caa0e54065586950295404a838abf062a022a8215001561f940f9503ca0dcae0b9403950eca06cac0b28332a09940195e1e940e95034a0d4ac1528052a1c940c95c0928112a00941f1583c501c543628162be03141d15068a028ac1228022a1e140e15c0c28342a0a1402158705030540828102bc00283fca0fe407e586f902f9407c83bcb83790179433c813cb00f20f7283b901b97f0d72057280b9073960ce404e504720072e1f640f6503b20db2c16c806ca1d640d65e0564196504b200b2c3cc81cca06641a65c14c804ca1c640c6581190219400c83f4be0fa407a50dd205d2c07483b4a0da405a5c3348134a01a41ea583a901a943548154bc0548394a0ca404a58229002943e481e4b81c906c941648064b0e920692814902497e01241e2507120312c3448144a02241c25c1848084a0824002587f103f140f88378bc1788078a1dc40dc58171067141388038b87b103b140d88358b05620162873103317c0988118a00c41f4583d101d143688168b80d1075141a880a8b0ca204a28051079178391019143488148b01220e228311011170422002287e103e1607841b8505c201c2ff0ec206c2816106616098401850f420742e06841a8505420142c3908190a04840885e00841f0507820382c3608160a03041d05c1a080a0a090401058781038140c08340be0a0402050e020602c0808100a00041ff9c1ff00ff21bf80bf980fe077e41bf00bf3c33f013f201f81ef983be01be435f015f380be073e419f009f3047c007c87de03de7e07781b7905bc01bcc3af01af205781979c12f002f21e780e79819e069e414f004f3c38f018f204780879801e07ee41f700f7386ee02ee407703b7306dc02dc866e026e7c03703d720eb806b986ae02ae405703973832e012e4117001730f9c079c81ce06ce782ce00ce43a701a73029c0c9c824e004e70f1c071c818e068e60a3802390e1c061cfe04380839001c0fecc1fb00fb21bd80bd9c07b03bb20dd805d986760276403b03db3c1db00db21ad80ad980b60736419b009b38236003643eb01eb303ac0dac82d600d67c3ab01ab2055819598256005643cb01cb381960696414b004b30e2c062c811602167801607e641f300f330dcc05cc80e60766706cc02cc86660266601981e99074c034cfc3530153202981c998326012641130013387c603c640e303633058c018c87460346781460246402303c33070c030c868602867010c0e0c830601066081800190ff407f4f81fa06fa417d007d30ef406f4817a067a704f400f487ba03ba606e81ae905740174f0e740674813a023a600e81f6907b403b4e1b680b6901b40eb4c1ad00ad219680969ff00b40f34839a019a61a680a6901340e34e0c68046904340034c3f501f5207a81ba9e0ba803a90ed406d4c0b50335209a801a9c3d501d5206a81aa982aa00aa439501953e04a808a900540f94c1e500e521b280b29c06503a520d280529824a004a43c501c53c0c5034520a280229870a030a408501053800a07f241f900f930de405e480f207727e0dc805c90ce404e4c03903d920ec806c9c3590159202c81cc983320132411900193c3e901e9207481b4982d200d243a901a93815206524129002930f240724819206927c149004921c480c4981120212400903f1383e201e243710171301c40ec483620162786620262403103d130744034486a202a2701440e44832201226088800890f840784fe07081b0905840184c3a101a1205080909c02103c120e08060986820282404103813c181008120808000987fc03fc40fe037e382fc00fc43be01be302f80cf8827c007c7c3de01de206f01af182bc00bc439e019e3813c023c401e03ee307b803b886dc02dc780dc075c41ae00ae30cb804b8805c079c707380338869c029c602701c7106380238fc10e000e21fb00fb181ec06ec417600763876c036c40b60336304d800d887ac03ac781ac06ac4156005630e580658812c022c700580f9883cc01cc61b300b3101980e98f834c014c4126002630f180718818c068c705180118870c030c60430083100180fe8f07e803e886f402f4603d01dd106e802e8e19d009d100e80f68c1da00da21ad00ad1fe02d01cd106680268c11a001a21f500f51c0ea036a20b5003518754035440aa032a3c12a002a21e500e5181940694414a004a387140314408a010a300280fc883e401e47c3720172203901d9183640164433201323806407a441d200d230d48054880a407247832401244112001230f88078881c406c47058801888744034460510091100880f08fc1c200c221a100a11808407044182008238204000443fc01fc303f00df082f800f878778037840bc033c304f000f087b803b8703700d7082b800b861ce00ce102700470f803807d841ec00ec30db005b080d80758706b002b086580258601601e6107300330f0d3005308098071860c60046104300030e1fa00fa103d00dd0c174007421da00da1fc0b40334209a001a187a803a840d40354382a800a843940194302500450802807c8783c801c843640164301900e908348014870490009087880388606201a2105100110f8708030840840104300100fe083f001f070de005e080f0077060dc005c10ce004e0f00e00f6083b001b061ac00ac101600e60e0cc004c104600060c3e801e8207401b41f82d000d043a801a8302a00ca08250005070f2007208190069060a4002410e200620f02200420801007e060f8007810dc005c0e03801d8106c002c0c3300130201801e81f0740034086a002a0602801c8106400240e088000810f800780c0e0036020b000301e1d000d0102800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x390105a58332c13360d5b1b54c22344d5329e110208fc4255532791055e8c94419793ca99a54895c4722134a990c4832241c96287105784c2a6100208ab04a5824ac19e20e2111244eca6165a0c83055e8e4a419793d29862c8240417a608e307b14e4a618460ec3076283f741eba0a6c9714c242c1e5936298754827a24c5309bb07c083b2c1595322993e08dc8244530dfb1c804f0a6100220491d648d2244b9223c904a5820ac12562a891bd882dc419e20e410586828c2479308ab077d8e404151a228892e4c2ffc2ffe097f06bf8b6241a122a8904a5892c462113ac9859682ffc2ffe21491c808e52412fe0d7f16c48342443120e4b05658252c1d96086b04dd8994418320819055e832f415da0a1d05364e52610020e2105468992242930bfb1f4483b2c13560d089324c89241a1229511f448e40244930801045582aac129608cb049583d2c6093327105784812614f630b104a58392c1156218906844ae26129608cb065d829ac62112d8985558e7c411960ebb13284a62615e231898544824b243133a8904004fa2610020dfb046583d2c75130e2119844aa26125639309944c3e8c1f052289867882cac119639509a44c32ec1d76094b0465824ac155625309f84c3aec137608cb076582aac15963b809984c20441f012309875d826ec11960ecb055582b2c6f01290985858380a62132651040c8860418312e09869683d8c1dc60de304718278c17c60bf306798242c116a0f2d077e833d26013094b04658392c19760a6b13f8c2004165a0819060c83da416d20a6d059483e024be30f3105384e7c611560aab04a58232c10d60f4b1b78c206467020c189d78c328412012af186968a8c41f2a0ca104808358c19c60de305b182b8c17c60b0b06c58242c78a12771867e83bf41f060f2d06c58f5c615c60a0a96b8c392c1156378092b8c2004152222710684822ac1556094b0465824ac1e960b711938c39041f01227184008204419120f8105b88392c50e3094b04954c1c615220f809038c37f46d613fb186728268c105937b18400823541396092b043582dc419120e4106848244415560929046582fa41e96092107c04dac652620df49358c2ffc45620bd9041c82d3a45630bff0fff8359c1fb20d269258c39ac19960f2b1c984c2c61002097b046582cac16e2095106f0829ec12f6094b0465822ac1656253186848e4c619120b709498c37cc17e60b63047182c2c13163b9107d18240a54630d2d044182ecc1f660b6304f18302c1d160c8b1dc883a0c58a13fd1847183c2a5fa30d7d07964df4610020b2d0540826b41b2a0ff504078ad4455a20d0912a08a7461912093b059d8252c11960a2b05958eb461b620f709568c22ac1956094b05a5824ac12760e2b0496836c41cea0f709068c2e6c1f36094b05a5824ec1956254095a8c2a3414aa0a5b04ad8252c119608ab1ca8c2cec4a81295186848f9444a81215187168f946167608cb05958b1824ca30b2d078e83a7414d9325185968864419053c519dc88b1461f460903068183bf450a30c7d07964c1461d86205185ae829b27f230ae307e94be4616c6379186b1824024f23249105964ee461a5a08831ac883e0c137a0dbd07014d64617460cfd04814e64616c60df294c8c2f0c11da0adc90c8caa4414da081d07ee83c0c17860ec29548c2cb4190608ed05ae83c0c1e460ec29248c32741a3a0a6c9448c395461230c1d0690836527e2308010596832f41caa0c1d069083e041b2a35a106a54b44618b23511961083b4a4a230e9b14f04e44610023ae104a5824ac1d360a5b1ef08350453c2346104828df841ee20bd1068482aac11960f4b075d83e0440822fe18690825526fc308010710836c41f020e2b05a58352a7bc3080106aa8295440820b1d11d04a78610020b2d046a835041a2a0ced05b682af275c30b2d0725822ac19760d09102082af4197a2f611470c355412aa0ced060e829b25ec3080106ad8332c1e560811064483e047ac30e2107b84b58610020a8d0716824ec1676094b0465828ac11560b2b06848322415e20f7104828f1861c420db09630c322415e134618400824ac15e20cf105e8839041c422fa1868483e04155608cb07a54ae861196095a99d0c2d8c1da523a1855d834841b2a35a185a583e6a4b430add1cd0c28441a1129a1845e832f41ada0adc9f50c8104111a0d549b50c34b4192a08951550c24041e5a0de305f18242a59430e19058c4d28619063c4111904e28612960efa9450c2b8c1fe530a1846c8216241430fa904804fc8616162f2185b1832ca6e430b2d06418217418ba08bc9990c26244f812321846a82f6c13120acc9a90c23341a11252184a5822aa724308010750821841f012121864182aac1bf634409b10c24b4157a0cbd1510c208c15460ec29110c268c19c93c218465829aa58430b6306e94d08616fa092e9210c27ec70430b4b051d820b26043082307614808615560d089fe0c242c12020be306f149f0614f63bc184a58af0611560d0899e0ca504408234c09ee0c3bc41e2e085707f84970610020cbb075d8252c1196092b0555837844a82095106a883dc265830ef10fff82a9c10ce0ff09a60c20043ffe0a7b04bd8252c11960e4b04ad8355416c20ba107308309c140e0f809ea0c3aec11960aab12a0c24b47283098906844a50619060a8d1020835541c5a092d055e832f414b60aa304118f10612960efb07614d1061d86244186668342270830ef1071b832dc1fe12041859682a74163a0a6c9bc0c200415223b8187c0820441a113381974082002470308010596836ac14f60abd04a082bb413320f2890c0c20041c962e819340825041f01268184908200275030c351540c2a8c10593281840082cb416d20f6907c0829b415960ecb04dd4c20610020b1b04a58392c19222701860883e027603090107f88cc0619c60ae306494f4061de217ff058f832fc1fe13901864182ffc2ffe220104bf835fc1efe0f1f055f8218c14c60ec29100c320c17fe0c6307318258c1bfe099f07df833fc1d85) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801064182114188a0f87058b8d454642a20a5067282c6c1136094b04658392c165630489edac86d411052db586848c2a41f4a35149cdac202418120b09185a486d612a60f5305b18278c1d160c8b07c182e8c1a0522b59c5a82a347d2a1fff04d38c2d2716b1fff1d4a82a9a616b0b2d0fff8fa54104e086704b382d9c1ece0c0717ca8c154446a0e2d049d82cec1e76094b04658332c1976095b06bd88104197a28e1055e488d619060ecd1eea824b412760f3b04a58332c1976087b077d835ec40820cbd1c0c82a8c450a0ec29eeac7ffc15120ccd046683e9c16fa0dfd07fa8f1645cb22931106a8b95465820b3b04a582ac411960cbb06fa8256c40820b1504aa4835619061fff1cfc8b95412960cbb077d8cf041d860be507e68df64174e0dfd149882ac41bea3e55864a824025cab092b07b8838c41bfa2e5907018cb0416160bc505b1832cc1af20da904804c15610020ba1073083e025f2b0c83072583d2c1596094b046583b2c12760a7b04dd838b4125a2041109082a8c19793e95978a88a525d2b0bff0fff8359c752b0b61054689254452b098904964f25612aa0a5505b683452492b093b059d8252c11960e4b05958f4525e2b093b059d8252c11960e4b05958e4847a2b2189064483dc26a2b3215140a49456128a0ad907e4837a412a60d5305b18238c11a609d3070c83c62642b08010fff82d8417420e6107538be82702b3e7907a54a05619060bff0bff87ffc4f8a0985072283e1c162e0af7040f83c7c193e0a9f04cf82e7c1f3e0e4305a183a9c109e0d2f053782a34414a08011932835c4647233651292824b472d2094b052d82f6c14f62321158283f444c52204099b2c20041faa0c351f328252c1c960cbb07c088104168231789f32c296c12760a7b052a824b41cea25109932c2354634a3ba51a528252c14b60bdb049d838b4125a0fd505668df84122a0a549dd2cc8e41ee20c35049582cac129608cb065d825ec534b2041065e4c696100225250716824b4614a0f811e5283dc41256094b18924f296494a094b1a52c28ac1b6124a5852d88c84122a3de09852ce0841a9520a584608344419220bcf066c82aa41b8a3c79048048c96165a0f5d055e83db41b312525849d8252c1c96312585e5833ac19760be1040082cb41f020991060882e64199e0945056c83f247af20ae906548ade416b20e6d061e829b24f8b0bff19e28c8a419fd33c585ff85ffc4e8a0d7f05468200465f23e391d62824b2438b0801045589fe412960a5b17f04eb1610020d09045582aac129608cb0415824ac1e960f710720828c41f020e7506908ad424e8b0b2d064185ffc3ffe3e8505de83ef41886094307bf83d9c151a20450400834245ac208ab065582aac12960b4b0465824ac14760f4b07b8820b41c8230709022c200411aa0d710684822ac1556094b046582b6c17b6093b07a5824b41c420acd07c08350412e93e858bff87ffc53720a671d42c2a34550b3bc11b824ca161a420f809142c2cb419060cbd055e8b9e410460d3d04968307416762f0595d0825526e0b093b053d898141c592b05864182354157a0d550411839d415992505864182aac135608cb076583aec17f6204117fc4981619060d09065582aac13560b4b046583b2c14760ebb05fd88104197a381915404bfe660420abc9bfcc2d041f0127f98400822ac1556094b04658296c1e960d5506a083e0273f3088306b18338c64f20b63057182bf416160d8b182c83e0a65f30d09065582d2c1c563c609a7cc220c1ec60ce3047182b8c14960d8b07c183f1417460afd05914ade61a5a0da905d48aa827af3095306a982d8c11c608d304e98b28262f334c1065e485e61d763e798465880825cf30b2d065e82af4187a2050953cc810412a9327986b18c56477713c7986b183d8c19c60b63047182b8c12a60bd3066982ba41f320fc9050c4eee611060d63067182d8c15c60b0b06c583e0c73730ba304814a6e61a1232b90555881045d7308cb075d4dae611ba0f5d1d5cc3b0c1fba0a6c995cc2004165a0d090455832ac155609ab04a582d2c11960ecb074d8296c14f60f9b075d82fec197a38191c88822344a2226a9072a83404183a0d949f1ccef0412752e39854688104197625c104a5824ea647308010716824ec1676094b04658392c16560f81072083dc27fb30d95060e832f26fb30ef1172c8d7645bb20ff104288394410e92dd984a68bb626bb30ef304f982d8c11c60e8b0785889627db30ba319444bb6616fa0ed1063a49b6619060845062283e7c109e0c85166cc339469b30b1b15c48226a71b3086906bc4a36678420818986cc2694120520d98555826ac11960ecb075d82fec56b326511c0c4cd6611560aab04a58232c10d60f4b075d899444fe1315985b183e8c16160902972cc3c4c15260b6305f182c2c1f162259982c8ee4278b30d6313b482d8c1f460a7d142cc2c2c1a05305987d1829f41a053f9986428f0a25f330c090584895a41df209050782832141aca2d69168c82844723208110bff8da6475320a8d07574da662ffe0a8d04a74ea6610023319064883e041c960acb04a583b2c1d360a5b053d826ec6d513f1985968320c11aa082d042182a8c53413319877885ffc151a33e8968cc5ffc3ffe0a8d05334e46610020a11054883a444612081107c08392c12960a5b053d85ffc59d20b0d04a78dfa41d5d381985968320c157a0cbd041e828f460a137e9877885ffc59d20b0d19f4c351c14ae0b1f065f83b3c185e0cef056c83f241b8a0dfd055482ba412a60b630789832cc1fe20ab106bc4b3a64a222041072a820d4197928e9854c891a41aa520e985b18238c1d160f0b1dc849da61ac60ce305b182b8c16160d8b1dc84b5a62ffe0a8d07bf495a6151a30689cb4c30ec1059296985b182c2a62d30b2d064189944157a0cbd041e829b416ba0aed0761830641df6346984a5821aa48d308e304e94e1a67fa20f329434c252c551130698bff87ffc1efe0a671024895c45512348904088322412960b71077d834ac1e56) (ReplayFast.packedGroup 6 0xbd30734831624ec7094b16b84ed8e165a08d5044e829b41976094b05dd8266419b9396395918252c1c9608ab061d832ec1df639011f518d18c64c70bff0bff825fc4ca20d7e9a31c2004165a0bff1351834a41f020a9113d1833fc5d8527a385968320c4ca20f35062e82b0c1a8608bd06bd8cc8419960f3b10d1c20b414593ea385ff836fc4ca20fbe9351c2cb465462ec29551c2b8c1b1532a3840082cb419060bff062e8330c15860cff079a822f41cf60b4b05d582504734208a89591c2ffc2ffe0b1b049d829ec4c460cff04bf8258c1e6a37209091c200411aa0941074c824424c470bff0bff8db0c133e0fbf06bf8e70c165a0c83069a8227414da0e8904c482aec1d76230905a58232c14760dfb1c808fec4145935c385a5827ea4b87284304004e70e165a0d0905558232c1d762ec3844e829b26d870c830bff83c744ca20abb075d826ec169608cb0765831ec15560dfb05658e404731a3d43068482134189a0abf079a828b27a870a090400825041d120f8106728990c19060ea31bc0832441a79264385c8822f274870883070982c4c16c60be3060583a2c151631829c21c248450870f8104c88352c16960fca97c1cf08411353783854c8326411b20e1895c1c2b6410520de891c1c5ffc1d5e0df91cc14d60e15e20bd106844e60e2ffe3b0307574c60e4d060f8290c1c2b641bd209e904148ade24d070d2d07d18240c1a0609fd14284f20e579a222c9641c32441f013483846582aaa49070f8304808362c15c60ce29041c252c19753f03851882bc25e070cd90554827a24e070d2507614ec0e166a23029581c3e8c1cfa0d029181cedf4540617ff14ce828441d9e325d06ae8254c1ea60b6304f183a2c19163b909501cb3f4100208d515e08252c13960f6b050d829ec404208cb07a583aec7efa0d090755826ac19960ecb05b582fec65fa0d010648824441232204105968320c76520abd119282374757132fd8bff8a974653a0ece967ecaf0412960a7b10108232c1d7629a51fbece4041a12377d85fd83b2c13553b7d84608baf4777a0d2d044185ffc17c22021046583d2c54ba0ecf04a282b641f92325d04a98354c7af20b63047183aa41ba60c0b07458274c56ba0a9906ae825741f060ddd07964eef6677a094b10de4cef610020a7b04088a6741f020a5d07a5822f41196222890dec20041c963308975ec5ffc1dba203d0584890f4797a325d11ce4f2f61de20d2d059685ffc12a60b6307f183c4c1ba60c0b07f88d8f414da0e6d079683ea4427a0c3f049e830bc19b20825058883162427b0f11054a832c41041363d8bff830f4107a0c2f061f833641d520891041283162487b080104dd83b2c15963308901ec5ffc62ba095306a982d8c11c60f1304698374c18160e8b04e98a5741d9e0945056c83f2442f20ef1069682cb42ffe3b5d0796839b412ba0a6d078c82a64107a0e1907f0830fc1d520891062c820941fe13b5d87d48ad7611060d1105f08f5e415320c5906ae830941f05295d9c0a8a97262bb17ff192e83b3c74ba0c2f061e8f17274bb0cd91b144a9764e020800992ec2b641f920de89e2ec85e410020b2d0536881041eba0c1107c08392c1e96094b0465829ec1bf63901055e48e7614220ece9ecec21241a620a709acec3364135209e89ccec25145539299d8bff82f8414220ecf04a282b641f9228e906f44aa761f920a98994ec2b641f9239ec9e4ec2cb4723a0abc9a4ec2004165a0a5b072d82d6c12960b4b076582f2c1df60bab04b58c47470320a110408826441242391d87f482bb41151311d86418b9e41c7a0ec2970eca3841659361d8400832ec1376094b07658296c15962c1d84aa820446509241d840083674150a336d065e82af410220f8104908206410d60e6b04a58332c19760efb057d8c94273db0de917c88254a63db088304a282b641f920de904a98354c16c608e3061983a2c1e660a3907c1839f4197128ed84208200261db080106d0829841f012f6d84988212414e1276d84008268418c20f8099b6c392c1e960acb04a58232c1d960f7b06fd826ec5551216d85718212a7cdb326d05ab8327c137e2bcd17164a9b652ea0c829936c2004685a38ad04a88354416a20e09048483d5c19020d170482823c412560b2b04a58232c17960feb077d8226c1676097b0716824b4555a0c8307bc8339411460a2307614aab6190609a3071283b0c13220823061a822f2715b080106418af346c5a2e2d04228311414de0905067282c6c1136094b04658392c165639210578833c41c8209b107c04b8b61b22222c9b16c320c109a08ef0496824147199222d9f4a8ad34120a27c49a16c29e47f9a0a97040f8397c579a300c9fe6c96347a9a2bcd0557834bc60192bcd8641823541e0a38cd0716824b4189a3b4d06048390c731a0b1b078d8226c12960b4b04658392c1fb60b2b1c9082b3410620af09c66c200412760b3b04a58232c1c960b2b1c9088632769b3e9515a6ce0547242234d9854834227a9b08010641825441aa20b510704824241eae0e170782823c412560d2b05958252c169608cb061d83bec17d60fbb044d82cec12f60e2d04968f6341d8609a307e683394118a3f189ec6c320c14460fc307dc496361a72368c9cc6c320c108a0c4506724863615e20cf107208e8326d1b080106418a834109a0c4d062b836fc1412092d049d834ec1676094b05a58232c1c960a2b065d830ac1656095b1c9088434721a0d0106d88c8e2721b080107c0828c47ac1210d8400881047d4209551306c350465093a0d871083e02541b3c0d077382bdc60193c0d97ba8bfd4601a0a9f0427835844db1300d9f4a82d847f322db497fac200412a20d51070483d5c1902080906f3832141ac230b10578824ac1a560b2b07958252c169608cb066582f2c19760efb070d8226c1cd626511d948e06419ca0819072c826425eeb08010641833a4736a2a7504a8835441c120f5705b08b8e41ee22975849582cac129608cb077d82cec12f6362107164a9d678ea27c11b908ea1278eb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26bb9b558d0ea75770de104004aaee1276282b059d48aee16260be305454b2ee11fa0bed07c1827a41dd20e7d1b89482ee19760efb1c0c4bcee165a0c83055e832f411ba0f5d051e820f41d863d930536494ee461226509c9dcc4741321293b84498324c11c60ae30559838cc18720e789d1dc2cb41906085d06a7836bc160a262a9a1dc8c244a55243b9f6c8220a70770c830527832bc160a34db16c4898ac4856321b16c98e24c197a0925068483b0c1312081110cd4a76e5e56087098edc7ffc18020aa1102d82df418260dfd04f18344c1916087104d28280a69b70b0506418c86c5b12242b065e834241ab20ea3040882c9412360d1b04a582d2c14b6251106a58de047e21295b85be82ae262b7094d04444856e134a0f25179583c4c11260c9305b18238c15c60b0b0559838cc48b70dfd0501825e416fa0c38902dc3bc415c20ee1064382e1c1c0a321b12158bfac4c5609c50712832f414ba0987076e8cbaa43370b5d05168ca04186a269b84168206468d20c3a994dcbe443ffe081305504b26e14f625211cd04926e149e0e0507b74a26e1de20883057082fc4190e0e05058282e1c1b0e0b7d0458837f415a20c71070982c4c41d60b6305f1835741d160a8b07c182e8c14052a1b94f08fc4264370f6116c48d36419ca0e8906844906e18660e3305b182b8c1c260c9315754bfae190e0e8713f5cb62473413beb87788220c1ac60f63067182d8c11c60ae3058582fcc1b160a0305d183e8c1f060b8d07c6833d255d72f2b07384cbae11b230a11a888226259d70dfd1a75c2ae412f238eb979082cca51d70aa31a504c3ae160a34209075c244c162608e305f18274c1516089907528280a46d70d0d1f358233452d5356b87128a1aa4ad70b731e35823ca52d72f9506848c3b443893e6b8496824ec12960e4b065d8c3b46f55326b86058282c78d70b6305718384c19262f2b05384a1ae61020ce49835c3bc41e622faa9fd5cbe441de52fab86988ec026f5708010596824ec16760f3b19798252c11960ccb05cd8256c1af62a791848832f27d5708a104804baae1ac23f989b55c9db41e960acb046583b2c45570dfb1ee94f2ae11260c93047182b8c17a60ce3048082f041b820c589795c83cc1de1372b8542890ac5da62d7313b6890741a113d2b86b183c4c625609009295c90ac197a0a3d18b44c4ae1de22f6d0738823441fe1362b9f8c828b24c570abd053d825ec129608cb0725829ac4eda36f09215c29ec12f6282b84a58232c1c960cbb053589db4621127cb85ff87ffc140e0f35076348f2e11960f4b13b64b72e165a0fed050e832f273970ef111658c3cc43970d2d07898324c16c60ae304a98338c141620729165c3bc41fc20f450624829c41ce20f09066889e2c5696095305b18358c7e253b4b85a582faa56970d2d0441827a443060bc104808358c1ec60ce307718894c16c608e305718278c1da60e5305f98334c1b160cf304b483864116a089505f68226419ea0d5d04e683e0a4f17238b04f482f0474e6090091c5c2ffc2ffe1fff04a98354c16a60b63047182b8c10e60db30739835cc16aa0e35056a825741de20fe10624839c41e120cd1050a8335241170d2d07098344c16c609e306b18302c1ea620729185c2004165a0c830fff8235418ae0dbf05048290c18ce29e3049d834ec16760f3b04a582d2c11960ccb072582e6c19760dcb07dd8256c1af630ed10208cecc157a0911056e834041a8208ad1af9c3954106a0d949cf9c220c7db2090298f9c392c6f0121f386968220c64f2305907c18348c11fa23729979c9d8c127522f386978e634140a0a6e9a79c2ffc3ffe0fbf1f368319a61e73d9d07f8483ce10920c4907f84bdce11aa09cb0495824ec5312091099b9cd484125923738796825f41a052d73845582aac1356094b046583b2c14f60f7b075d82fec555126739bd98220a74e70d2d06b18378c64f20b6305f18254c12162b8304f48c1ce17da0f2c9039cae0c13d220a107964dece63da0a831ad94eece631208f095d9c252c1fd533b39b9082cb411aa29a096d9cf8cc430535b386968c97463da095307a98f6d417460b6304f1835f418160c8b0796823f412053cb38641820b41d8635c3051d4e2ce19060a7b06bd8252c19960c3b064d8fec24e670f1305b18254c6125333387098344c16c609e306b183d4c6125393385968320c11aa29909099cbc0c7c67088304a983d4c16c609e3060583a2c1916268307c182bf47371243385ff87ffc7202096306fd8359c176e08cb07a58e48277a709050782832146a2923d39349834b27ba709bb1c0c4b74e190608d5058d82f6c14f60ce505668308c15792ed387258252c14f6372119b64ab4e1c0a0b05071748b4e17fe1fff069383cd4169d24d385b1831f46c2528d387788358c19c60b6305718384c19260ff106248234410e1235394b483c4a7aa70b131d2182f8c17460afd05458240a62a70b131d2182f8c151635909b29c22d4156608e307b94a94e12763f93079d4894e1a5a0d6306f182d8c17c6095304858d67457060f2c9fc9c252c19960cbb077d835ec56b12b93864183b0c62d23d93975c837ea5b270efb06fd8252c1196086b07a583aec4fe13e9386728252c1635369392718d44a4d270de3193c82f8c1dfa2e289149cbe0c19c93c9387f88312469270cd107384924e56260cf09c49c24ec60120b3a9849ce9741201209385388fc4e1e6209009789c2a9414e13713856c838a24e2708e304f9831d256273bc104954cc4e165a0c830791820741a79351385ff8267c1f7e0cff1f098984c73c53e1391848e78a5c272763053d4d84e1f4628589309cc84c7dc53a13868482044590532138400832ec1d7609bb04a58232c1d960b1b0555837ec1596390106488e63477013be3865d83aec129608cb049d837ec72023d4092f1cce84153139e3976182cb253c70c8304268313414593ee38400832ec1576094b05a5821ac1f960be904908264259c7080104088e10a49c70b2d06418e58c10ba0b9d1db14fd8e1ca6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bcf0778827841e8e09c707438361c170e0e4704a2822c415a231db144d4c1be1de2088306c282e141f0a0a1f0497831bc61d60ad104588b3aa5b5f3a1304004d6be1a5a0cb3060583cb417fa27ce90d7c34b41c260ed3043882a645e560c2906498f5c41e593caf864182af4197a0a5d076e8ecbc12963a2f05fa824b41c5a082314754ecbe10020b2d04358296c4a220e551f88825041a420c1d07f48365412b208e9062d83b2c1f553a2f865d83bec623a3d7716678ef3a585f0d2d05968220c19060c0b074583cb41f060e6d04e18eae24f9f0c6906bc4ef3e4b1e3dcf16e789d3c1b2d3dcf90a7828fa5b9f39cf14278873c18dd39cf850f83cfc1a7e2f0e90e7c3bc41106284f05c283e1461d608b106fe8380c7e4209789667c3bc415c20ee104f083a1c1b0e0b8704c3825141b8a32ea93a7c3bc410a20c51052882f9c102e0a17048b837141bfa094505be8d3aa429f0ef1044183634171a0f8d1c1d8926c15a20b7d0458837f41f6a0ef51cc883bca509f3f8f0577827bc5e1d3f8f8458837f4671e09af07d7897dc7bed338f856882df4611e0e03115d821c24b1f0d2d0464833241fee0977053b82ddc11ee08b10568825141b8a0e791c758a56a591f3d531847839c410e20b31194d4c23e134a2f2b11a98340a5e1f25f71887820fc10be08af05b7822c41bfa256b1bbd822d452623e5504fa4c43e441e0e2f046782b4416fa0945120d8c41c14720ab89107c22c41bfa215b05388384c16260b6305f1830cc19660e8b0545890ec1406245b05be837141b9d3df786968885c1dca28f692fbc34b45dee0ee5042f839bc116228f6977bcca6c158209c107608a3dc16de082f06fe83714526209f51b29835e251ef0ef1172c8c05c5e560871066882b441fe20f2f15698373440e13d7785968dae419053577840082cb412760d3b059d83cec12960b4b04658332c17360cbb04cd8256c1af60abd065e8b8741a1a29e114484c1de165a0819060c8bede5b960aed053649ede3ffe0ef916db8e24c557609f906534b6de3ffe3cb714db83014144d29b78641890ac5b120cbd06848c86c1d460d5904c48b38c4d360a2c9e5bc2a3454da27d69a5bc7ffc54a630e71d0b8965c666e0ef9143d83014144e3b3785468a9b45fad33378fff8d35c14f60e7b04bd8b84c12960b4b04658209c1c4e0aa704d38219c1cce0b67060383e9c1976099b0595829ac12b62fd705138203477ae221697ebc3214151a27d794c48aa1277af080105968235463ae0f8104ca839541a2a09ed049083fa263af329b05608db5c75ae0c189b6bc2004692e0b2c9d6bc7ffc160a08a7172c8c05c15a229da9a6bc7ffc5e7620bb055e832f451ce0b2704a583b74147a093d04138389c154e09a704338399c16ce0c0707d3821ac14b60f2707fa82364672e0a27110b89e5c6d2e329b070282b041d820cc10653837f41b8a0d79062c8fe441d652797840083e04132a309699cbc320c190a0a8d15c98208c1259259786868f05c125a0e2d04a58233414f626049b4bc200419060c1915c983d0410460e5505ea828b2692f0b2907a0829b41d2a0e54984bc2cb411aa0e9b052d829ec1caa0955055e833b41a1a0d149e8bc2cb4190608d5076183bec12960a5b05dd829ec1caa0abd130bc33b415b93a178400825841f420f80910bcfaec482d3c1786868b05e125a08cd15e04905e5cb22f2b10498c05e1c260b1305b182f8c1d160a8b112c4ef9e100232e7179d829ec129608ab1bc083e441dce0f17054b8215c16ae0ed70580820246b4e266706f34cb9e56ce2e13065e828f46f020c351282828b251cf20d91bc04c39e1c960f4b05658252c11960ecb053d88aaa56cf0801046a82c041012296714938b89a4acf0c8307e68f7ea52cf3bfb105d832f41296093b1b33c30d41459266786418bcec6c4e0a7b073d835ec12960b4b066583bec1ff60f3b051683f341d8609c3046e82b141c463ebb043e8f6d4612637fa9ad3ca94c464e2f3b053d839ec12f6094b05a58232c1df6099b07fd8256c6c4e092d068682cb4190608d5051683f341d860f61046e82b141c460fd5072a83bb41a292327846a8949c12962bfb105d4949e11aa09cb04884a49e1e9a0d0d07168b7ec4a8d2e2795fd8c7ea6c4f08d5179d829ec1cf60d7b04a582d2c19960e4b0455835ac12360f5b046d82dec1df60807047582fac1fb60c9b079d8eaec1eaa30471bc083b9c1e2e080105968320c1f22095105a882a5c10ae0b57076b820245a8e0fa5070282c141a2e0e1711a383d341d860a3d07e68368c146a0e1d040148d1e172e0ad119834b51e4a8e0e911f234951e19060f4d068683b0c1f9a0e2c9f23c320c11aa0acd05cb8abec108608dd1ec6833941c2e0ad105be8906c620e3d069823c320c470e0ec307e6838b46f0208d50404834341599238784008320c108609c305628333411ba0f4d068483e4412a20b51077383c5c152e085705ab83b5c1bce0b971d03833947b1a0e17056882df4483631071e83838941a2e330784588c54c18e13d07848c82c941b320a7905e4828e41d713107859983ccc16c608e307898244c55d53a07874882464182e0d99066c82f24700d3407993583cc47f8138079099837a41a2e3db5050282df41c2d37fb87488305a4ff70f4d17bd4efee11aa2bfb873d82d2c1b9609109efdc3b0c5bf70efb04a582eec14f60c3519d94c7ee190608d5105d82af41296082305ed82b3255f70c83046a82e9414462dd305668252c1fb620bb05a5839ea41f70b2d057683ca25ef70fcd07614ddee1ac628d31dbdc2d8c1c263d9c99bdc252c14f5237b85ff85ffc3ffe0d7f041c8299a72f70bff0fff8267c10720ea69f3dc2ffc3ffe0c8f041c8249a74f70bff0fff8281c10720ec69e3dcab4c48f52c7b85988f54c14e1247b85c7828141b1d287b92158c6ea60f737bb10dd481ee1a5a0883165d83cb26f770d2d078a83cc455e2326b12b5820541fca0f2d045a83bf45377293104fa4c6ee4a7626ba90ddc24047d770d6311e98934c4ed1) (ReplayFast.packedGroup 6 0xecd24089504412460fcd07c18265c1cfa7d01258082344f041541186418f2cc1d862567077d8cdec5e75481184c58362c11c60ae305f9823cc116a0ef4b7f0c252c1196086b053d83aecb68147e1864190784172e0d0d0496838b41e9a69e107e682a8c197a0e7b04bd8e2cc169608cb06e5829ac42460c18b4f0c320c79662b9307618e28414f541e1855a97b82fdc32a531abb57b861de208833930821f412fa0a7d05be8ab7c1c2e7b6105b18384c16166f61186c821c414e20cd106da8ca6c13820cc104fa82fcc1fe608e305718224c13160b9307f883e0c179a4140b7b0c34c41e62680123b08b9647b814761862493182f6c30d2d0441837cc18160e8b062583cb448760f832f308265c139a089504ee837d4164608b104e2830941a2e0c1706b48206416f22bb30435579861d220c1706128377416460ecd05168c7ec55f60e7b1da583ee2e4c3706107989a004e8c22f2b17c88384c98c3329b07385d1861e260a9305b182f8c1de60b0b07c59b004ca0170618778834b4f1020cd1319083df41bfa0efd067e8345cdd420e8b04c58362c1f160b63047182b8c17c60e1307798364c19c60a0b0549824041e5a2f2b07f88305414e20cc13e5082e241d9a0d7505168293417696ea18778890ecf142285905b18358c1e26099304808bcac1fe20dcd078882e24f94309c5041283de4182e0feb06b48252c10d60818bc50c265c61ce3be7194d834441d220ec1060b9bc8416c62858b790c3bc417fe0f1304698374c1a160ff105ee8209418b20a59046c82862c6430bff0bff87ffcfa02782104cb8c39c77ce329b05f082704cc42243b050182c2c1e16088b05b18238c15c6087306f9839cc1ae64c20b310c2ffc2ffe1fff07458262c17160b6304718278c14e6097305f9831cc98430e3504fa82d541d6a09b5066a5e0861de22c1f05b182c2c140609a5121d829c413160f8b194d8238c17c60c9505f982a4c1bea0dcd07f85af061c0a0b05068b8385cc78308b105be82b44f1015dc1a0e08392412ca0d09045582aac129608cb0435829ec1e960ebb055e8e85c60ed41c18fff8d2dca1820f2104708e85c1ec20e4b07a58209c1c4e0aa704d38219c1cce0b6706038289c129608cb049d82aac90020fa7060283834442d58c186418235415ba08231b15543063ffe27b71abb8ecdc4b2e7c8105538219c16ce0a2707d382034d6815b41983b82af2d6831fff36409f204104e0e2704d38399c180e0ba707d391404fc82097d053e8ab7ca282301704388b9645e55514186da8da8453754141851282e22fc837a812a209f40419a22c1f05b182c2c140609a5121d829c413160f8b194d8270411c60be305f982a4c1bea0dcd1960551063ffe0dfd06538381466b2480107d382b4419a208a732c082d8c1c260b0b23c082a4c17c60f8b2ac051e063ffe2f2b1960829c41b9a329b066083424198a558104c58238c1b266e8105c45560648760d02b2c0c7ffc1ac60f1304c9824045e5632c106e683c441a120b8906629ba06138a0825067283c9c11360d69146c5ea063ffe7881258083e9c1bfa0ca707028cd6490017c8194db8381489016c818fff8289c6a7e29b7053c91206160a325ebc40c34b411064b01077e833f4b6020b6307898302c1d162f2b079683e0c10e20c15072689c4c12255b0187098c23c10e14b01be80821c4134a2f2b11a98280afa030e13058982d8c17c60e8b05459940648760a02a280c7ffc5dfe510116af82c14536e395ea880c7ffc78f6353f14db8329c66b20d310798920041f4e680122008feacd802379105b18204c1c260b0b0501826947dfd6c0185ba821d41f6a0c1507268ab7a8803097d053e8ab7c6ffd680186688c1aa90030d0d19b95c0061a5a0883060583a2c1e5a0c7d07c14dffe1de23dff05b183c4c1fe20b0906844f7fe3ffe0813070982c2c63fe2f2b1f7f4c7fe15260be3195f4fbfe15420e70977fc34e45abe2b5f1a9f83bc411060d310798896fc7f7e0efd067e8adfc46fe0d4505a283fc41f060a9305f183e2a56ff0d7d073e8ab7a46ff0ef106968220c68fe0b630789830cc18160e8b07f8828e41e5a243b07c182ae41cba0d4d0459885b41b85347f8fff8204c16660ab9051c82a8448353fbf98df8a6fc16fa2cbf059982c2c15720a03051c890ec55460e3292dfc3bc411a23b0094dfcb4fc457d31bf8778835141fe20f13054982d8c17c60b0b195fc3e2c73e522bf9f9f8a424597f0b63061983a2c1472243b055c8e1a414053f3f86be839f46fbe383f051c82d8c10a60b330514822e25a7f0945149f4d4fe3ffe0a271eaf828da527f0f31106f88b7c1afa0e7d156f8e0fc16c60e1304808ca6c19c60e7105718324c5e55383f86968220c16e60df3060583a2c7dbd37df86968220c14660e330499834cc11c60ae304f182f8c17e60d8b070582bcc7dbf0f830796822d4139a0895067a4ab7e1a5a2771044148b7e5f220b3310cf826e411ea0f7506148b824120120df9bc882d8c1666295b051c8ca6c48352b5f8fff82e9c1ade3d5f87028a6da5abf1fff053c8a57c72bf08b105134a57e5d56325f14db4857e129608cb052d829ec1d763a5f855e8b8741979325f91b588dbc1bae08e704db8241c196e0d3707db838dc1e6e0c37045b828dc16fa0ff506fe8dbbc106e0945114f82ac41d623a9f17c88867e166609b906148da8477d609009d4fc3b44120233011c2048a7e17c20ef1198f83c94114a0bc5050182c2c1e160b63047183c4c1d260ff107688c56a663f2fef07688b3bc583e0b63076982c2c14060ea5121d8262c171608e304f182acc15a60979070c82ce416312c1f87788358c1e260df3048083fc4192a0dcd06fa4bfbe1a5a290905b18358c19660c0b0745835e448760a0307858238c1e6609b9061483cb414d209009b77cb26c157a0cbd1d978252c19760efb1ebb4b3be76de0b6305858280c4876098b06c58238c15c60ab306718cdba76df0d6306598cdbe71b2090091b7cf2bc14f6094b0725822ac4a822c9b05fa8b6bc60de)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7b073d825ec12960b4b04658392c1b9608eb04cd8256c1f020d210488825541caa0d99068693ea613da0d14bbd4c5ffce6120e7f05bf8351c14ae090f058f82d7c197e59a904a750ea6165a08d5073d825ec169608cb04cd8256c1caa0ced068a566a610020b2d064185ffc11aa75c9053d839ec12f60d7b04a582d2c11960ccb0725822ac1dd60feb065d836ec1df60dcb05d582fac13360ffb060d8256c1bb60cfb064d83e0411820be11cd08348419220e21049083b3c12220955072a830bc66420ad907448322417ea6a2905d883fe4ec520ce53494829d41c2a0a6d0794831e41d5e5bc9064183a8c1946091cb494c2cb4190608d507468345419da0eed071183c0c19460ec2bb14c5ffc1f4a63c9075783f24128a7228b514c5ffc5f320eb6b914c2cb411060c830bff8235417627fc907468345416060d050736833b419de0e2306e283b0cc112092306ae8920aff930b2d0641829d41e1a0e15278483a1414da0ffd2de4c3b0c13860e2337c482974733963c9844283c141d1a0a75070a83ca4ae1175c9855e832f414ba0edd258482304b5a20b09054882004165a17ff046a830fcbe92094b06f58296c177623811f8882f841d120c890508834441a420c910676894441d9e393304aa830bc15ba0ad905fa8223413860eb706029be24733a0eaf25c4831e2be9317ff072583bac1fd60cbb043d83bec7aee311d07678cc4c185e0ad910c48b38c17c20e89064483444ef1274892ec4834e4156a7149075b8223479517149864185ffc1ff25a890677833e4138a0ea3069e83b0c1bda09c305e199a2416960e5b170e82fd4df127f89054c83294a092684905b183c4c13262c2f1e80827341711684985098384c13a20870a824c3bc41a623cab07f85fe261a5a082915505be261da620e904e95de262ffe0ef907d292e241c720eaf057c9e222971317ff069c828141e0a0cef2d4483adabb137489069c956245f323ca8aac4c320c2ffe0eb707fc96a2419de0cf9075183b0c1786668905a58396c13b608fb170e8c9441d19668985d582fac41f60c78ad44c2aa41b8a08b1062c8a4ec10663d0117958278c1b9a0f9305c45d2262ffe0e390757823e4f1130fc904a2833bc15320aa906e28b442c11317ff075b822c46b5e0be112f153c26111a0f0d3cf855c26140a08850782824e41d1a0c31043c52c26dfa20800b984c2004165a236b2c8483e041c960d4b18738252c16960a7b184b83e6c7fb15909840082a441a420e21049096b44612e0e890508832241312094b1f3583bac1fd60c3b065d82a34191a5409072a8396c12b60b4b046583eec1676097b1b1555026165a7ff1055e832f453c20ced04cd829b416960fdd069d8868affe30b2d0641823541cf6097b06bd82d2c11960ccb05f58266c18360f3b068a828b41dda09ed04168e2cc114609a33cf88281412720878bcf8c3a141c720af8b4f8c2004165a0c830bff87ffc19d20b9d3c7883eb410ba0c5d066182b0c1eae0cad04bf8259c6e420f61053d825ec7476094b0465834e411560a6b195183fa412425330bc78c320c2ffe1fff2ed897ac4130a0845062283e1c162e0897057b827dc103e0d1f078f8327c173e0c09072182d0c1d4e0b4907b089b64126e2cd9077c83814160a0a6f0697909c4141a08010608835041c824931070f834341aaa0a5b072d8256c12960b4b04658336c1db60fbb04bd832d412ea3933055e509c61002487104a58296c14f63097065e820d41a423f1107c082154eea1487184008392c18760f8104008235415220d211abb820b41c5a0a2d068682b341fb6083b05a58232c1cb60e7b06cd8a7841ca95db1840085ffc3ffe0c57070782afc18ce0b4907b08a78c4616093b04a58392c6aee0a91138057ac62ffe1fff20c8839fc16fe0d47052b8395c121e0d0f058f82d7c197e0a6707b0992c412ca0a490684822acdfc20aaab258c20042ffe2eab1b9583adc180a4b51070282c1419de0eaf05069e344a2620d012498824fc122a533136988395414b668311de054cc6197a0a7b04a5822ac437a0d08b698c2cb4183a6530ba98c252c17360d94b298c2044106a0d0906ca8d68419554931856882df4591d5131ad6882c24d06217ff0458918c414220ecf04a282f84e06146318400829ec1cf6097b04a582d2c11960e4b05d5829ac1bb60f8107468348412420a11072a83fa41c2a08a8b418c296c410640d0b818c2004157a0cbd052e83b7497a26fd187c083d2c159630e7046583b2c4b860dfb04dd8c47297a30801059685ffc11820d21049082a4419220e55061f830bc19da08d923688252c19760a6d06f683f747a2e09c327688373469f20900a768cf4044b7e0f1305b1886ba8da30dab04358f272b5a308d50684822ac155609ab04a58232c1d9609cb053d83aec17f60abd065e8f5dc122178d190e29dd44e1a20d08a468c2c845e0970d184008d874583a40d184ad8232c12f60abd1a4e832f2eea30e4b05658252c1d960a5b053d826ec74bd4b518bff898ac4fd6343b12158d3645b120a5d0767830fc197a0be1068883b74bca20bf528a88d8741a115151983b8b87412d60ecb05ad5794610020b2d04418320c2ffe0d09058483a2410220ce504e283a8c1ab20c2f16718970c11b2081904608348410d60c6b04b58f45c12960b4b07658270c16ba091b065d8266c16b60a6d0592839541bda0a7905f28a7847ec60ab504718224c1ce60f7304058262c7a022f2b045a82d341f060d3105e683b5413aa0cfd05c48375419ea28a105c95064610020b2d0fff9424415920ec904f382a04135a092705a483d841fd2086b0635829ac12d6094b05a58232c1d9608ab05cd8266c1676097b05ad92004197a29e11af95424610021fff2ee083e4412a20d5105a88381c1dce0f17054b8215c16ae0ed704048309c16920f613a888301417f20ce705468f532ea237ee13c888283492226910bc88c339c151a3e6cb488c300c8fc149118441832141c0a0b0506738345c1c2e6bc10458837f4172e0d0d0496838b41e9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa53074582a2c12d20bed1cf955d161a5a0bff075483ea417822c7b05178c9ac14e20eef076c83cb41a265cb904f182ebc1ea60a0515c18273c118a356ab4a2c358c76f64238b8a2c22ac1356094b0765824ec17f6092d13fd838b2ec8b1fff39229f1141e0e0ee734228389ad48b2f2b1ece990e2e48b1fff062382a5cd08a09a6be22c7ffca88a0ce106038381cd08954458fff92114178e0ed705b39a11616926138a422c7ffcc2f20827061382a9c10ce0e670503820143ffe7985059393264b2724b85072483422970b1fff31c282fd4d90963858fff95614144e0a0d0fff9c21490020fa6aac2c2ec48b09658594c4834228b0b76f93c825e6163ffe0d19056c9d2141f12668505fa93a14144e56853b7c9f5e29d0b2f2b07d88872aad0b0ff507d359a16b90a1fff39428289cedf25d793c825ca165e560c9305718338c7d5669b8ae42c7ffcd90b5885068683e9ae90b1fff370283e9ca10a0bf52c42c7ffc151a0a273842d2964442d5085bd0296c141fea1fff110b8289cedf267052ebc8f2dace0b1fff04828b6cc194d5b05879083fd4baf279051f558358c19c60de305b182b8c17c64138ba82c320c199a0d8911108f2caf20b1fff051387ffc796e6b19048283c1416120ca7115a8229adc0b56f905fa9e814faf21fff050693be2f40b08010fff8219414ca096507248342411560cab0555826ac12960b4b046583b2c1b560deb052d82eec14f6081b063d83d2c13d60ebb05fd82af4197a3819188e8297472662e1d07938cc4c1e426ef932fc8229cee320bb90620824e41f020c21051095462cbf30fc904a2837a493b2095305a98209416c60ae30745826cc48760da4b77cdcde410014ef985139dbe65f2a3054ab7cc7ffca6f2208b16d98329c4ce608a7050283434172a74f917ca9f5e460aa4ad905135d3e610021fff0532835241c920a270684839c411560aab07a88252c11960dab06f58296c17760a7b075d82af4197a3933170e831e4e6f30a41107d54de61e420d0d34bc9f5e64b2e5d79849d82cec1e76094b04658332c1976095b06bd8e97ad2f30e490684822ac42be0aaab0bcc2d247576613907c883c5c10ae0b57369c83fe4ae7259d9069682834d37240793adc941e41c260913058982d8c11c60be3060583a2c18a60a8b121d8e7cc1a06096d103d541e614e23ebb1f89501e6442e75b906f483ba415b20fe72c9c838b41d9a53b905b18384c14e20bc110dd54ee61ac60b7306f982404116a0bc107e082bd2eb73095307a982d8c13c60d6306898824ad3730d2d04d282a945e56308f07898324c16c60ae304a982c2c14160de904f48240c12da3072b55cc2834b9723ebb1a039e0e412020aa512f8572e61a5a0883070982c4c16c60be3060583a2c1516243b15818e7cc1a060f83047e8bf42fe730a0d04588d01c88723d53178955ce617ea5b3906868885c172d5b399f558358c19c60de3068682d8c15c60be3209c82e5ada730ce7269cc2a34f2723d4caa9cc320c125a2a2107165e4e61bf23e6cac9cc24ec1e76094b0665835ec8b31613986c89cb6282730b0b06c58242c43e56e398641824b41c5a0fcd1a20598e610460aa31e595e8e6190608d504968208c159a2bc104a582f6a84730ef106b18338c16c60ae307098324c792564399a4983fc288733ebb3c1cc34b497b22f2b10498384c1a260b1305b18278c17c60e8b07a982a2c487609e91cf98d6441a060bed380052f661a5a0f13054982d8c17c60953058583e2c13d239f31dc8890ec17da28510681567667d5669d985068faea93b30ef107e48251464ba251504a98354c44a6273305b18238c1fe208d304e983f846f056ad9856c92b66411639cab96cc2004e61262d986809946285b30bff0bff87ffc1cfe097f06bf82dfc1a8e0b47052b8395c121e0b1f05af832fc14ce585907c48219414ca096504a4829241d6e0d090455832ac155609ab264c8252c169608cb076583b3c10d60deb052d82eec14f6081b063d83d2c1d760bfb060282af4197a3819188e8e4cc185e3313046c9e164129e30ed170e82fd4e4b24a598450886eae4b30b2d0bff88e0c5b66208b0538839c419de0e3107a8833e45f6e0c78bc2cc9db460ed58598bff9f264bf326059060283adac0b317ff175582014129d5f998bff9d6641d6e2eab294c83a847242243d07258352c1e9630e704a582d2c11960a7b07e5837ec72760cbcbaccdaa64b3320c0d183d5166619760efb384c56666d3e2529905308368461da0e4b07a582b2c61ce094b046583b2c14f60dfb04dd832f4623a25c2b54cc3c84c53269f1294cc2044ef5162999d78824347d757c998400982641a025ad0a64cc22ac155609ab04a58232c1d960a7b075d82fece1330abd1ebb832f2c13353310684822ac12960a7b338c92c62ee33087933f4831e2ce3330e711848de046efa3818b58cc3e9477a54b198684832ac155609ab05a58232c1d960fcb075d82fec727555198502833e2ca330b2d2bf49c864197a0c1d3698830249c320d0d048a8355414b608353a9853866106a0d9505cd8216c129608cb05ed824ec1c766018b90cc200414f60e7b04bd835ec12960b4b04658332c18760fdb04ad83cec10220d4106aa834344f8260198641823541c860b430566828b41faa082cabf4dfba48fd167e98502824e28fd3080104088350418220e55052d8396c12b6094b05a58232c11560c3b07ed83eec1676097b065e83424190608d5072182b34145a0c351f8c5fba619060d0d04aa8296c12b6094b0465830ec1676097b07168ea04197972e984008320c2ffe77a9042283114148a0e4507c382c5c15ee081f078f83024109e52692db483434eea20f813db48255412b608cb04bd832f41a220edd32b45eda61a420800adb4de9a4197a0edd040083444cad20f8107258252c14b62511184b820d47e2165698400823041a420a910648838841242309705e78252c19b20feb043d8cc4c15f20a6f0554837147a517a698400829ec8752094b07258ca12a4d30801059682354157a) (ReplayFast.packedGroup 6 0x6c0d85ff82d3cc81a540da3fa903d2c81b0bff3c5a82d3af01b0b6115a85603642a22c6105959d3d41196089b059d9d41412595ff5864191fd41e8608c307e38275c8ee947f59d5d82ffc3ffe69f506b28e40412c60efb05fd8335c133e0fbf06b38252c1d96243310a4826ac55120d08b4fac2ffc3ffe66f5317a82614112e099f075382a34579a3e6d06fc834bacdeb1fff062b8247c18ce29e305468d3cc1df238ccb17ac7ffc91ea0c2723ba573d6e28a0c82b67ac235451da0e10ba7ac24ac1656094b0465822ac1df60b3b371c523d68eea0bff078b934e419ad40f5855b824dc166e0d07067391dd2eeeb1fff06a482d24144d477585ff87ffc86ea0bb7043b8289c12c60935325250dd617fe1fff263a8209c1c4e0aa704d38219c1cce0d6705b383d9c180e0963049a82a34edf25325065d83aec129608cb0402824ac12760aab0496838b41d9a6585048283c14d6320ca7045382c247ba94c75869a9bed416c20a8d283a8359472023f7d077d8852450d15075bfda981d6719a30a912a05fed61df22e95358c5bed612c60a8d23da83be47d2a6b18a3dace334125a0b6118548e502976b0bff0bff87ffc1afe0f7f05a38395c1e3e0f5f055f8299c1d6e0949235a8359472020efb06fd82fec129608cb076583d2c13563921068488624551166b586e88e8328d6b0b35216c82d8440820cbb075d826ec129608cb0765824ac15560acb06848322443126a2907b85e2d617fe17ff0fff83fe4cc6a08e505b29b8d4ba6a097f06bf83dfc1cae0d0f078f83d7c157e0a67052483424155608cb075d82cd4408242d8ae9ac2ffc3ffe0b4907248309c124e0ea706d38319c12ce0d6707b383424155608cb075d824d4a6496e358bff87ffc140e0b4905a3598d675760bff0bff87ffce06a0a0107008301c1c0e0b0707c38211c128e0d47046382b1c1b8e083904b183cd4f88a4835a25288102e06b0bff0bff87ffcb9aa0e7f04bf835fc16fe0f7f052b8395c121e0d0f058f83c7c16be0f5f065f82afc14ce237b2cec98752dbab0801077d837ec129608cb052d83d2c1d7630ed10208a9e44c1a0d54b0eac28342ffe34073f9c9a76419de23833c1c8281415b20cd90767830bc118a356b1c8082fec1d9609ab1cd05735610020bff0fff93954131a0f97062b8303c1c1e091f072f8357c137e0dbf07df831fc14fe0c6704b183cd4107229e3049d834ec16760f3b04a582d2c11960ccb0725832ec1336095b06bd945541e42230b060888104c2aa0f81068682a4454355155bf2a9855661da20412ebc5f95617ea0d0d110b838fa9cab0bff0fff9365415ca0c97074b837dc1fde0c1f04af82b7c13be0bdf06d38258c1e6a08392cec9b59418be0a0d3f9c9aae47d76340704b782cbcf0720a05056c83364159e561507e75de5619060c55052d8256c129608cb045583bec1676097b0496838b4dc720cbd331c82af29b2b0bff0fff93254130a0b17044b82bdc13ee081f068f8327c153e099f05cf83e7c1d4e397b04b183cd4b3b24a952e4a8c3b4a52a0e4aa54ac81041976529584a59fce4d5720b1b117957256100262d939745325617fe1fff290a83d2415ce09e7077b82fdc141e0f0f064783a3c124e3e7b04b183cd4b3b26514bb8ac235417b6093b0566824b2f62b093b05089e8e2d62b0c833e8a82cf41c7a0d99056283b0afa2b0c83045e82d6411ba2702ba8ac2af4aa720cbcb28adfce4141a7085067b8d01c101e69d9355c9e0e41eee0ad9066c828141cee0d772b0ac23141c4a0ce5058d82a6c12960ecb045d8f05aa42b0bff0fff98f941f220ee7078b82a5c10ae0b5707ab8335c1dae09d706138258c1e6a083905068faec7d567f39355c8d01c1a2e0e173c1c94c94140a0ad9066c832ec1fce7ce5060b58f9617fe1fff36728209c1c4e0aa704d38219c1cce096706b382d9c1ece09632cec87ffcd57208a7049a87ffcfe720a0d1f5d8329c680e0a053c1c83d6415b20cd9299282c9c1e4e0cbb3e72c23141c4a3e92b672c34d417fe4d651c808258c18c60efb06fd82fec13fe08d7044783a7c1dbe0bbf047f8252c11960ecb049d83d2c1356736505fa83434e10a0b3eb9b2cde04faca24211a90830b2facb0bff059f9b5961c1a7084a6b2c2e54caca0a0d34b25959617fe0b0f044782a3c88c96965a3d29b9941d7a0ad706cf8377c10fe0aff252c5b99617fe666506ab9119411ad6665b93283e74113e0cdf075f83bfc94b1726585ff9d194f8ca4465076f5f19617fe3eab3232911941d3d746585ff91194177d6465bc3291196107264a4bc32c2ffc13fe08ff1f5d521969f4a0f81040082cec1196095b06a083552df4b093b12a053e9610020b3b04658256c5fc147a5877896f14107245a504288314413e20df104ab8355c15ae0c7129928ef8c1a1a301706cb516961de276a505f78297c11be0cdf06ef94c9477c60d0d042f8c05c5cb26a44bb52c220cf94a0ebd04c18360c17060eff29928ef8c1a1a0f3f34a28905af94b5d25319295294ce4a0ebf325255296113e64a5a9929129619760abb075d88c2412960b4b0465824ec17760a7b051d82aac1a120a1104c48d8aace4b21bb07ce94c9477c60d0d069f9a5141201532590209d912c64b0d9f043f82bfc43755d2584609c494ca4a0d9f057f97892ca4b08012c928227c824959258400978941f3a4124b892c20041d7e087f2092dd9147e122040af12df0941f520bc134dc829c41c260b1305b182f8c1d160a8b121d8e7cc1a060cfd38005f096d5b269b93a12972e44be174259a0383cc488720a7107528384c12260d13058982d8c11c609e305f183a2c18a60f5305458ee441dd20d03063e838a2b78b0bff04ff8235c1d3e0edf05df823fcd37256c510dd8b1ec1dde75b904f483ba474ba0f59056c83a94145e09cf226282ebcb9723d2b073882d8c1e722858ab62d5d14b18a0a710738822c417fe0eef05ff8d01c88723d9d07ac82b6419b225bf04e7828bc175e44c58462828146ad558c586968384c16263d53199982d8c17c6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2b07959d3d416960ccb04cd8356c13220d21068082cb411aa3c94b11ec2004d87a74f5071082642d87b0801335a82bc2e87b092b049d8a622c87b0bff05db9903417b24eccb41ec2ffc3ffe0cd72dae8309ac07b0bff34ee96d74cfba0bb7320682f64c79957dd869a93572cfbb53dd049582cac129608cb059d834d4582d53dd84009377472420af1067883f4474194ddd872583d2c129608cb049d82aac1a6a4800b4eec2ffc3ffe0d672d6e94b74126a425d06ec98374119a2b131c0a8c1544082624d1ac156b763ffe0a272c2683f64c79952dd849a909741bb260dd04668ac4c702a305505788d60c1cea08ab06aa8252c14b548dd84e5824acd9ea0af0b06ec24b412760d3b059d8252c169608cb04558372c16566cf51ac156d7610720f3526ae52d7674f627cb26ae54d76105a3cb3061d833341296093b049653576165a0c8305ff85ffc3ffe425d06d682eb41f5a0cc305618331c1eae0cff04bf8259c12c60b491b90829ec12960e4b29068353cf16a0db71c9082a347905425d8bff87ffcf73a08e5371a9fe741efe0e57068783c7c1ebe0abf05339147485b232630524885e2ff3b0bff0fff82d24eeea0da706b383d9ca41a584cbdced39b4abda451d39f694874dc3a096320ce9d67413ee0c1f25068213aeb3b1fff2cce9c6741d2e6e9d06d3566763ffe09e7374e8249ae33b4a0d31068379cdd39419d87078357c941a0e4eb74ec2004165a531d2b8e82b241d9209c9078082a04151a0b61270e83194120a771d0684967b411560cab04d58252c16960ecb07b5824ec14f60fcb057582fec1b3275153d1c9ac54b9ea0990bb8eca7444529571d840082cb4d63a09e506f29e032d63b4a0d2a1682a34d799531da08e97034f16a0c4f309c8810413760ecb05658c3b4f239451da42691fb2f23b73ed290e9b874b81a09633c5a8313cbc39411d863b9e2d417ad5e1da41a97252dc3b6a1d04005387610020bb123f69cfb4a43a0963310e9a8761d020981250682a1aa43b0bff2df65887610020b2d35f682004165a678d054696034a79a0d09056483b2413920f010540822acb3da642d04a59d3d4b9ea082b07b5837ac87da3f02a3f6c5ffc1a1e4bb4adf6c323c99596bed84f28379456a173ed8596821b418da6a0ca1f6c2004165a0ac904e483724151a67ccaaf6dc7b4148e0e9707ef93b32b3db08d504888ef04139571ed9d5d82ffc3ffe7d6d29b693bb4f75a0d66a776c2cb419060bff39b6831b41d7a0f4304618371c15ae09d705478367c1bbe087f057f82ab418860dff35b683d84173a0a8d0686821dc117e0c0527b682c141c0a086f31e0837ba9edb4f8d13159edb411aa0bbb12d05edb612966e8d35465adb61ec20b9d30865cdb6a41a678ca9b6c5ffc1efe0e5727665f5b62ffe1fff06b28e404e09a0efb06fd8252c1196086b07a583aecfcda0e57068797e3414cd7e6d85ff8258c19ae4ecca736c200417fe0bf527569b6b4c4da0b8104438323c131e09632906589b617fe1fff3436837fc1d8e0cd704cf8277c1f7e0d67175582834176d686d840082cb412c657ad04f283794148e0e97060f8357c1fbe524cabd6ceaec3ffe5bad3dd6c3d9ca4195bad8641948341e8608c304eb9f6b4141a0876bed6c32141ac26074b6d6c2ffc2ffe1fff06bf83dfc168e0e57068783c7c1ebe0abf05338baac1d6e6ead36ea8e402dd5b0c0d262653ab6fe5a66ad242692ed2cd5b1fff26568258c855a0a47074b8307c1abe64ad06d350ab63ffe4a0d069382a1cc1594cad85ff837fc13be6c0cb256c2004165a60ad04f283794189e78b53c0682cdac15b4a0d07a79f0b2fe5b0801059682ffc2ffe1fff05c082b241d9209c904438279c13ee0e0f06878323c131e0f0105408249c18ee09633c5a82f5c16c2762d2c06834241156094b0495824ec5ee60af10716990b41faa3e64bb16c24141fea080f21169d3d4b9ea6fa506848252c17a20a2b1d68508b641a237d0be16d50b4941a0de735e6828341fad542da50683e3ac85b0a110684822ac195609ab04a582d2c1d960f6b049d829ec1f960aeb05fd9d454d62a0990b3e6c23141b320db904189ec52d79b2bcd1f3682fe41b1d53cdac0688d32c79b0b2d05ff85ffc3ffe79cd05d68331c19fe097f37668259af39b080105ff85ffc3ffe3abb2766836041cae0cd706139bb3612c66c4ca766c2e542ffe1fff3a668343c1ebe0a6726268359472020efb06fd8252c1196086b07a583aecbf1974cd85ff87ffcce9a0d651c808258c1df60dfb06478277c1ace094b046583d8410d60f4b075d968346de1674d85ff87ffcd69a09df21265ad36e69a093529065cd3610020b2d0fff827941bca0c1f06af822041d5a0da7079a82d24173a0f61072a8296c1cb6095b04a582d2c119608ab061d8372c1f760b3b04bd82af4197a08d51cd082444af1a58c0a926c2e74ef29624d9a4183aea849b0d6705a4834d4cf196c4d869a94832989b0bff0bff87ffc1afe0a67059a9a7c2b09b1fff3c5a8349a909b17ff3fc65c13617fe17ff06ff8258c1efd7f8dbc5a8253abf1b276d19318dbc29f1b0aab11e58e7c2af1b09891b3359e3617fe1fff04ff82b1c1d8e08d7066b8223c191e0e9f04cf83b7c177e0fbf047f8359cd81a2eab05db9243417ea7e8d077c82ffc1a1a4e0d059f5fa361ec20d0d2b465ba361c960c3b1bc095232ad1b468d04ce8da4a8d1b39f13d8697234d51b428d07258252c1276450d051650a36f21a3941051657236a11a094b0725830eca91b0c8316d783424105a2ce307448268c45260818a846c200410d60b1b060c820641242094106848970c1d120e5906725ec3610020b2d046a8cbcc63e6094b043583a6c14b6450d060c828b412820fd527d4839528a1b244111905e436167608cb05358dbc2921b0f611df196834c21b21c537d28252c1c967a0d12a05383617fe0b05070282ebcc7820eeebd06d219410015a0d84ce8e78ad41b0f4f2506de2d4bfea40f4a906c2e54d3e1620d8fff8349cf16a540cae06d03d41fad) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xda6b7fec2ffc3ffe4bfd049383a9c18ce096706b390bf4b5b94bfd85ff96d74191e099f067f967f4abf95dfd85ff87ffc1bfe5b5d07b3557f617fe1fff325e96b741acd59fd85ff82ec4fdfa5b5d06ff8323c13be64bcbf7ec2ffc3ffe092707538369c18ce096706b383d9c12c642fd0732832149aba4775116950bf6c07a0935212e827641bb25a7d2cbe8924c10020b2d06418235460aa0e4b06a583d2c1596094b05a58232c1d96092b074d8296c12760a7b3b8a831ec15560dfb04dd823c4f4720843371c8310440820f3d069e822b4183a0d15062a565f6857a381506848200411560aab04a58232c12560a5b075d82bc440822a7906aa82c846ff15a7daede90af4e87a094b072582e6c1976080110209e1f415e2298906e882cec91a20f80bc3ec2004165a0c83046a834ac16560f2b3a7a82d2c11960ccb07dd82cec12f60d5b0496838b454f22121066682c841b2a0aa3045682b741e795dbda95e8252c1c960cbb05968320c11aa30550678834ac16560f2b3a7a82d2c11960ccb07dd82cec12f60d5b0496838b4a6ba0ccd0551881041aaa2617079e54af61256093b1dd950af612e20935212e8376460aa0e4b04a592372c97b0bff2dae83efcc07a643d2bee83b641a6a0b61249e8924cb67a0e4b07a58252c1196092b049d82aaccb095b3d84008342411560cab04a582d2c12560a5b049d83f2c15e20e2d1d06820041a020b4104c883f5414a9493d84009d0f412960e4b05e5988f419e2) (ReplayFast.packedGroup 2 0x1fff230182d941eca26b111bd9480c19d278b5388182a34144d710385ff9180c16ca0f65135888deca4060ce93c5a96d74151a0bb6a301d357417fe17ff0fff82e44a0060a66a901c5ffc9806097f07bf88decc79a451ca601d2d74d07a5dfd30019bff41cca4d5d069a82ffc3ffe5003849a8359ac0070bff0fff8277cb6ba)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 100 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 100 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 104, 121, 141, 143, 155, 158, 193, 201, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 104 ||| 2 ^ 121 ||| 2 ^ 141 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 214).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h141 : (2 ^ 141 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h65, h77, h87, h104, h121, h141, h143, h155, h158, h193, h201, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed313Bank.L0Data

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
theorem Packed313Bank.L0Proof : Packed313Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L0Data.last (assign p) (Packed313Bank.L0Data.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b52 : assign p 52 = false := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L0Data.block (assign p) result b1 b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b100 b107


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3e681e6a07350d9a059a80cd61d340d35029a864d024d7009a0f1a838d40c68346b051a0ffe808d43868186bc0868106a0ffd001a0fea83f5607d41bd505ea80f50775706ea03fe86ff417f807fb0efe02ea837f40bf833abe19fc09fd00fe87bf03bf40dfb0d7e057e80bf439f813ab807507b5419fa0ed406d586b502b5405aa1cd40cd5e04d408d5006a87d503d540eab027e047e803f43ef836ab82d500d541efa1d540d5581550655412aa077c0155f8795039540caa1a540a550dbec16f806fa1d7d012a0e2ae0c540455042a801507e560f9407950dca82e500e578765035f41b2a0594199504cac03283d2a0e950d4a054ae02941c95064a8125015f60894197d004a87c503c57c12f802fa07150f3e0d8a839f60b14067d0d3e80c5029f70e8a013e871f418f80a2b023e048a821f400f83f7bc1f78022a07bd0f0a0dde818560bbc1a15050a80ef008570e0a060a876f41b780b7b020a0cde8205400283fcbf83f9026f4037a07e41be505f2c3d7807ca1de5075e06f2e05e406bd0cf28279007961ee40ee50d5e81b906b9782af00af4397a0cbc0ae50172c39c819ca04e5025e0472e00e41f6507b281d906d960b6403650eb2822f03597c0ac832ca096500b20f328399606641a650532802f009970e3206328119410c83e7b0fd207d281e943748174bc07483b4a0f3d06d202d28669609a401a50f5283a901a970d52055280a940e78394b0652025286cf41678067bf0452005287c943a781e4a072586c9034f4164a03241d25c1a480a4a092500920f12c1c480a7a06250d120512f0c9e0112870941848084a0825800907f141f8a07c41bc5c1788078a093d0ee206e2c0b88338a09c500e20f62f83b101b14358a0ac402c50e62c1988098a08c500620fa2e0f4407450da2804f02d1603441d4506a2878f015178651038f40c7a1a3c0945805107914147a023c1c3dc1c88187a06450d220522c0488388a0c4502220422ff0022021e87e141f080f0a1b8582e100e143b0a083c0d85c0b08330a0985001e00c2c3d080d0a1a850fee07eef03ee054280a143908190a0485822106f74010a1f040bddc07b83bba0ddd078202eec0e0833ba1b0505820182f8741034140a0a0904010504eec03b83c0a0e0503020502e02041edd076e870101b76040408050d6e800102b7787fe00b741ff219f809f90f7cc1df00df21af9057c017ce1cf81cdd066e833e013e608f800f90fbc813703de7e077808dd0dbc82de00de401bb0ebc06bc815e432f012f3805e07d743cf206781a79829e009e41eba075c0c79e04780879003c87ee03ee40f730dae05ae86ee417700773876e00d741b7205b819b9826e0757403721eb80eb9f035c06ae86ae415700572055d872e032e4097208b800b9c3e700e72195d04ae059cc3a701a7205390c9c049cf0f1c071c805743cb81cba063981970697414ba025c1c5dc347014720239062e0e1cc08b810ba0c39002e0fcefe0f9c0439041c800e01e743fb307ec0dec82f6407b03bb3837601764373a0b9c039d87670367433b209d8059de1ed8199d076c8267006740db30d6c0f4e82b641d3805b387360336411b200d8075982d6075641ab20558069df0d4e0cac825643cb0153a0e5980a70196434b20a580259c393838b20c59064e022cc10b03f3207990dcc05ccf01cc0ecc836640b303332049d826600664113a009c1f1dc3d301e3a071d0d8e058ec0d30063a1a99054c014cfc393019320499044c004c87c660f1807190d8c82c600c670e8c068c81464123002330f0c070c8186414300433c38303a3a0c19020c040c800661fe80fe903f486fa02fa701f40ef4834741bd00bd30cf404f487ba41dd00dd3e1ae80ae90174873a01474123b008e0674813a411d03c3b838701874343a0a1c021d803a07da41ed207681c1de0c1c1b69020e82da02076001c03690eb4835a015a70ff607f681fb432d037db05f60f3480fb41cd00cd3fe1a680a690134871a077b41bdb02f60cf6827b403d83ddb83bb01bb435da0aec02ed811a021a400d21fa80fa9e07a81ba90e76833b00ea409db0ed406d4816a433501353806a023b401da1f6c0f6d81aa06aa4155202a81ca9f0654025481db4115036da00a987ca03ca40e521b280b6dc165006521d2906940294c125002521e29071401b6f0eb606b6815b40c5032da096d805b028a4385204280029c1f900f921e6d0de405e4c3b901b920e6d03360d36fc14d804da05c90e36063686726046c09c90436807207b270764036486b24159000db01640fd683eb439900f5bc3758175a0cc9026401d68232600c81f4907a481d206d270ed606d6816b4169006930ea406a4815243358135be01ac1ead075681ab06ab4155b01560e56832b4095832938252005243c920e4808ad8192002b43e5a1a480a49e0f2c072d0124871203124089304240d96801243f101f1381e202e2407121d880b2d836201624065a19880989fc03103d121d2d0696029687226092c04890444804b002270f840f1681c241c5836130316058480c243a101a13c0a1012121a2d05160304808b61c2c0c2d02168082070270416020483fc40fe037e305f8001687f341f980be3e07cc1bcd0cf8827c02f34079b0ee606e6817343398139b807306bc415e202f01ecd873c03b340d9a1acc0acde02cc1ccd0678813c023c4199b0266046680dc401983e9b83d301d34369a09700171879c02d341ce2034c1d4df835301534329a094c1c710638c08e010e2007100a607d8e1e4c0e4d03d8819306ec60bb003b10ed8836c016c7866c026c43d621a4c06b10d58c156005621cb106580526e024c1c4d0626812c01136084c08b1002687e303e37c3e601e6207310d98059880cc61d300d310298824c004c70f1803c6838c43718171b03180d1880e3414603863c18603b1a043100180fe8c1b181fa207d10de805e8e03d0058d0ee883740174619d009d100e887b403b47f81b406b4415a202d01cd10668c09a0331a08d100680fa8e0f50075104c686d4006361e8c0e8d034686a302d4782a300d44051a1c8c0d5102a8c32a0191a095100a80f28e048c088d072886940294602501c510228821400147c3f201f2207910dc805c880e46008c1d9106c881640664704c800c887a441d200d230f860d4883c3415200523c39200e1a1b0d06480248822460b0c0091018687c4074370686078881c4436200a1b058801888243402183c1bf07060e88834440c180a220911804407844341a06100a0dc34201422021101060e08c3818181a0c1102080206f040604088004400183fc20fe181f807fd417c203e01de1c1bc00bc219e104f000f0c3dc01dc20ff5037003faf86b806fd415c20bf403f50170c39c03bea04e106fa0470e00e01f6107b086d802d86036005f50eb0867d0358781580658412c201601e6183980198414c209f401f5c3de81dea06f501300e30c18c008c21af504300030fe1fa00af507d081e800bd4374305d001d0876841b400b43873d0668419ea09a001a1813d023d401ea1f740f75e07741b7505ba80dd07a841d4303500d5082a8405403aeb835d015d432ea09740ca181280228401421f200721f0d900590805d406403a420d2181480248402421e201e75c1c400c421a2101100e10c1ce81842067502100410f0d3a053a800843f801f8207c186f0009d4178203c01dc1c1b800b8219c104e000e0c38e83d820ec10360063afc08e835820ac10160043a801d61fb40fb50e608330013070460006087d040f68376b07a003a086d0417681683c06803a8203b506a002a086506094006410eda87100310706da0fc083e040f000b6b0cda04da86e0417000703e01b40d8102c0866007ad43d030740075a81a040d68350380a007204190204801ab587c003c040e020ab40301e1d000d010480804000ad61e000e0103008280008070e000e5a832d418000803025a045a802d410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b0fc0876b41a8209ed12544e0663e9a08cd0bff820ec2df61dad04f683074145a0963068585c2c178a15e30ff1859bc17e616f30601824d43f693ee98bff85b74147a15cf0b70883041ae60b730af182f8c13c60cf30bf9824d47ed220e98bba8277a7ed3087504e887c026ed317ff0b728277a76d315e305f18278c1a1617f30f80828b413a239698ffe859d252d31e610ef84c5a6100208cd05ca835342bb61ddb05ed87f6c11960acb0f6582f2c3e9609ab055d832ac2d361df10f048302414c21e610fc0877041562097504fa8a6a46b531f3d045e879b415b929a995a485b94415121a985ca8cdc411961f5b0aed88dc41212168d04fa82d3279531f4d048a8785449531f011c54c28b410260c130f85482a6148616dd0b31828f43cca0acf060285b84629217ae9e94c5b9418ee159f043b82afc3b1a17e513788d8a456e21f1a9b14c233414862749169887b2c14762f49054685a8c13461df1065e87cf4135615ab0b6e8207411960acb0ed6823ac13760a9d05b6878f4161e1f610fd0856641ab20a591060879941332097306b987814189e1ee30af182cbc19b21f850fa482f4c2ba63f498af4858625e930a43146088dc24e930a4305e18edc256930a430b6e8598c147a1e650f67830142dc2086f18a4c8304180615d105b9859d417c617f29d24c2c8466621f4b066585b2c11960acb0f6587c6c3eb60a2b1b44481262b623b811820891045c822ac111e08c4444a223e7105ec8ebc44be23e8910c4880c41699218984c68a0c27d132f810fea8c2226d130d4d05a6827d411622d311144c290c172a0bc30f46834243cca17c506084c2262b620c4318f882034131a08f106a682d34196e097504fa85f944de20a43048489dc4119a0cbd0f9e820742dba089504d987b8c2dc6090b0b458e024578223709204c7d643f31380984668290c17862d310f65828ec3b5a0bad054e8bd04181e1ffd0ff68b7c611521f009af8c7b8c2e6525f18ad88287c2f7e08f098f8c5f9445e121f184668290c18ba0a5d0f9e49bc612123bc09d78c56c4110e0c47047848bc62b620a431d3883534169a097504fa895c4532208f104438d5c44ee316a31db8c8dc456e308cb19b8c26ac6981237185ca87d6c12121e8c9ab8cc0446b2125718400856ec119609ab0bd08d3027ce315b105ff8247c18fe08f09d38c56c418863f31047882a143d0a08870bf28c1c270e30c8d0ef84a1c6191a174c9838c2004148633d10add85eec778208cb0ae587d2c13560cdb054d831343cc61f6116608782414c21e610f32825d43f02158f0602834143bc209af060785d3c19b20895049487664662209b29f98c56c418861ff5050685f9444612b318465826aa666308010590822843f012d318521876ac3ef63c409c98c5a8c14c617229898c26cc2b661ee30af1825cc14e60cd50b2a8c8c62dba27c09118c7d843f420ad50f2a825cc3dc60c729418c56c477a2203184fa8be042dca15ef0f9f823c277a3174d068688d8267a315b106218b44412ea09f50afa8be043faa17e514c8823c4196e0c1f0461857bc79a232d18f71826cc11293cd184668290c2dc6097304858262c6b222591045e879b4112a0bb30bd987f8c1826084b0f69891443b5a083b061d828ec11960acb0f6587c6c16760adb0ed5856741a0a1df106268782468a31e630f324914617fe09ed044e8bd04181e0a7d05fc85a0c3e020aa50b1085da41a520cc105ee827526b231f3d12c8c5b743ec209d494c8c56c418861ff5060682834552216550b2e88c4255230c73053987b8c2bc60c9304b9877cc2b660ad5043a87ed4192a0b41060182f424e2308c90f0c4ec463d96096a9588c5e2c66231ee3061948c463e7a16dd14084b4462e9a0d0d1708494462b6216b70f3b823c2622315b10fb785e7c11e12e1197c08290c3faa2fe10bf28e04458223c409e08c79f4185d2c118bbd8d04615960adb06264e0463f4230e09408c3354602308951008c25cc7fc31ee304d94bf862b620c430bd582f2c11f61f610fd08fb8411e20a0d0f2a831cc3dc609730bf282b527dc317e505218c3842e4616a3044687cf42bde16dd04ea825cc3dc609b3067a8225261c30a43053187cf42cba175505398578c2b661775044a48d86100215b104668290c17fe0b951450823c4110e0cb70b5b87dbc143e091f15508d7045f0216e50f72857bc111a0c8d19e08ef0411960cbb1660876ac2f561ecb05e585b2c11f617230531822f43e7a1e6d0ed682b7413da166111a087e043e160d4113104aa8610020b2104508be043f0216e50b658ac842bdd28a18ad88310c17fe0a0d0623829dc2f7e3d21063f4ac863d960c8d1190c76ac3be13d2197c087f542dca1f3f04468323477822a211260820546c431f0b1310c7c04182608129510c290c3ec21fa1166082b542f56097305e587b8c11f60c730b918355414c627c18b2e87cf2778315bb15e0c232c678309ab0ef848f062b6209e70b8b823c26b830801041d828ec11961ecb0f95876ac2f422cc104488324415612ac18ad887ffc2c4e08a704784b3062e9a34c18484877c249831ee50ff28bd02518308cb05bd85c8a418309d50bca857525e8315b10fa688d0411e20bbf0b3f828b246831f4d060f82c7c145935418466827b43fca1dad04ea879b42dba1f3c9720c56c42fea0bef04784e90614860d4d05ea830f4788317231620c2a343be1344184b6876b2488315b10b8f879fc11e130418ad8822142fde08f097c0c56c42dbe0aef04784ee062b62176f0ecf823c24703080105f08b6063f0235818530877c24b03318104004e60610021f4b18c0cfa04430316410fc04fa06178208009740c2004119a0ba90bd487e043b5a22818ee582f2c3c752c81840087c6c11961f4b0ef08c2062cc21f809040c56c417fe091f04af831fc76031f0104788778c46030be30fc94f4062b6217ff0ff7856fc11e13901852182ffc2ffe22010bbf87dfc19fe081f0edf85d8c11c617229100c290c17fe1f63067182b8c3bfe0d1f053f85bfc2e45) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b5517a6c2d8c150616830ffe8ad363f7a0a2c99a6c3014116e15d10bba8300c7829254d925a832f4117a165d10ec85b74119609ab062d820ec16f61df1069a8e6d46dea304c9a26c5c8c489b0b5d0ed64e1362e46284d8b3187992609b2f0d0fea85dd479c92f8d8ad887d341886089504d9856cc17661ee30af187f8c12e608f30ef98292c1696084b04ea833542e12176504ca859d410ea1ebd05fe824d43b860b0d043e82d8c2d061e2504514bc36119a0a43064f876dc2bbe17df056f82dd4601a1dad05ae85d7444ea17230fc787ff4147a0acf0b7087b143eb2280d048782ca43fda08590f4582f8c2c65280d86828ea52601b0a43041e85f74159e17230fae87e3c3eb23a950fd0830143c0a0d050bd7824bc121e15d1060187e143e9227c49b7ac7d34119a0a4305b285f943c2a1db70aef85f7c15be22750ed6820f42fba0acf0b9187b143eba1f8f0fac8ea543f420af90602878141a0a17af04978243c2ba20c030fc287d2412521719043c8c9d66be20bd2913ac7d3418860a4305d682d742eba0a2d0b9187e3c12160b0b0ed187b8c17c60d4b0f258770c161a087d05b182914114539b584668290c4d0a09f50646859443eda0b4d0ed68776c2fba0acb0b918796c194609b4925ac2334172a35351342827d41ada0b4d0aed8776c11960acb04d58266c3be20a6105f24d4d63e9a3f95101a82be4180a1e0505b285f94122a1db7056f85ebc125e0b750601879f4686b0c83121ac5e2c706b1ee30b7187c02606b35250466480d67f2a0af906028781452aa1fd50bba8225413660bb30f7187f8c12e60a4b04258e554119609ab0ef887d34119a0c4305ca87d843cc2090904ea835342f3a16dd0eed87cf415961e6d055d82b743e463b558fa68310c6aaa1dc30b5e87af41905355586b182ff41505395590ec8d64252ab0adf0bd7824bc16ea1e7d06018574419062a558b3a85e2c3dc61df29e2ac7d341aca26c49a2ac7d3416ca17e50edb8577c2fbe3ca89fcac233414863a95046587c6c2bb621d906a687cf41212237104d1820743be20bc30f32856ac1ab20acb04dd878f2752b08010fa5826ac3be20c090530824243f020d4d0ee082f6c19623f158f65832aa5e2b090906a64dc562ffe0b7f047f835dc10be09df136287f542fca3ee5059a8225413661ee30b71823cc3be63eb8930ac5ffc180a166f190ac300c2ba23c158b3a822547fc21df2920ac233414860b95041d828ec2c7608cb0f658572c2cb60cbb0ed58296c3be20d350f308242418121db518f2c328c2eda0adc9f72c5ffc197e34a50ef88cd94117a16dd1e7248b96574a1f809e72c7d84602209d49a72cfd943b5a1e1d0bee85e0c41cb0ca30b914fd96119a0a430bb682d742f0608630b914cd96112a09b30ad982ecc3dc615e30ff1825cc3be6090b0525829cc109608010bff87e8414c21e6106048593c674a083b0f1d8232c17961f2b04ad8772c3bea1f810b828ae963b820cb099d2c56c43e9a39a505168d5042e1239689cd2c2334188617ff05d6825743b5a1755044e82c34111e1dc306b182ff417f20a829a52c233413561dab0bd58232c3d960bcb04ad859ec147608fb0efa87d843f4217051c928d496193a1f1d0ed64e496119a0c430521832f4117a165d0b6e8275412e60d730f718578c18e6164b0baa82c343b861da30b918328c16ba17830f0e876b24f8b16750b8c8af1663b21df299e2c7cc414121e649ee2ccc4417a52dc58400877043fa21f81059582b2c199521c58fb6835b419792ec58ee082ac26d8b1dc10fe849b162ffe0ae512628a51416ee2685063b85b94176d24c58400823342ffe0ce5062f82a7c2dca159f04fa82d342bb61ddb046582b2c13561e5b0ef883024410929458bff8fc142fca364504ef4b916181232789b22c9a143b6e15df0bef82b7c448b09e51e544f116169a15db05ed8232c3d9609ab06558ba12408b0c0904d84fe1610021f2b04d887ac42ca20a4119c2c7704470b1df10fc0876ac3d9616ca92c2c20ec147608cb0f6587cac3b562e8584d8830243be1268584fa82d342bb61ddb046582b2c13560c5b0f2d877c41a6a16511042c32343d693f05964c8bae42dba3d790bff8f41413be16e5113c4f4163e9a08cd1e6c8c014119615db10ec83534169a0cbd0fb0825d4103a20c11e94876b41ae60b730edb8577c2fbe0bad1db44c01610021f4d04668290c3e9609ab0f5d82dec3be2172305468353417b61ecb065587d843f420c0905308798441821f8104b9835043b821de10f71832c43c7a0bd30f028341413da081d065e8597440720c490b24830dc2c6e0cd9048c4f5e6166a227904fa82d342bb61ddb046582b2c13560c5b0f2d877c41a6a1651193cc24243d6922798ad885ffc11fe0d7704ef85dd45b7220c10b84833843e0209e30bf18eee62bc61fe305f985bcc126a087496dcc35cc16e615e305f18278c19e617f31f5cc24d47ed12eb9846685ffc3e7a08bd0b2e879b4597220e9186c4b2e6100208cd05218f3643b5a09ed044e8876411961f4b04d58316c16f61df1069a85c8c151a0ca30fae835343bb60bdb056587b2c3cb60cab0fd08302414c21db50fc0835043b820cb10f02880e43b6e16e5043b480e63e9a2bd90b7287b943d7e0abf12544af66121e1f8f0497833643f0a1f490f8085c642dc631d98f7182f4a43b30a4305ca87d6c2bb60d4d05a6824242d4622d984fa87a3279b3083b051d8232c3d9615db16988353261b308010bff82dfc11fe0d7719cc820ec14761e3b046587b2c17961f2b0ed58772c3be20c090530879843f02164f06a0877043bc20cb10ae782be4180a1e05068287d643e02166f04578223c2dc609290fa48ee663dc608d304b44ce663e9a08cd0bff876b413be09ed044e87f543dca0a2d04478242c3e161ee30609826cc102622998b4a8f2662c421f00964cc20043e9a08cd052185ffc172a0bc310d48c5a416fe08ff06bb8dda47dd21f3d045e879b413be1ee50bba8e06411960cbb056e879842cc21df10ed587b2c2d96) (ReplayFast.packedGroup 6 0x16f30f85824d4145a1ffd0fda4d6ce100208cd0b7487ba42f520ba90ed687f243f0136b38f688984a4d670bff171985f5c2ff227329159c7c0479670a211659c5b442c6134b384d5876ac11961ecb0b3585b2c7e6716e912c087ba26e670a210f8049cce3e9a2b43054a828843e0216e30ef18204c3dc60be3060985e2c3c961f0b1fa64b8ce10021f4d04668310c17fe0d05150987f541a7e3f130ba88984c12de32630be88f54c3be209ab0ed585eac11961ecb05e5859ac3bd6161b0f8d85b2c147608fb0fc08e404148216610b20833a42cf21e790b0e879943b5a0bad04b685ae4155e1f450afc87c8c7546375385fe87ff43b860a2d0f2582f8c16153d5384008233418860a4305ff82e54712608cb0b3587c6c19760cfb0f04829843cc209090fc08253c2d961dcb0f6582f2c3ef61e3b1c80879943cf20bc5067485c8c2e920b6d0f91876b419ba09ed0ad185ef44d261dc306b182ff454aa17029349c7d3414961e4b0f7182f8c11160b0b1a49c28b412ba166c9c49c7d2c135623809849c5ba43f821fd09f89c200417c239130ef8826ac3b5608cb0f6587cac2d96351386588944e14821f809c89c200414c20c090fc0832c43e963613846587caa4c271ef906018ea8a54271f4d062182ffc112a09b30ad98ad0c3dc615e30452878942bf208f30ef98242c14960b4b055789b8c2ea21675043a82ff43ffa0b03049a8770c145a0b0d0f2e8228a4dc70a4319b18232c3e9609ab066d82dec3be239010f228294419620cab0f658326c47023a951db1c799456c71e6306264cd8e10020b950fe587cac2cd60cb10604829043be217610ed5827243d960ce90b658a98e17821f809931c918c6e462aa30465827d47f092463840085f446f4608cb0fa5826ac5b012fa38bd4876b26f47080105ca87f2c2cd61f1b0f7485ba42c822e8112c0879e43b9216cb0bb087b2c3c121f7b1c8087992754728c30b3a4aa8e100237230465878ac3e56166b065887ba42dd20c09052082d442f922e809b91c26ac6b0239229d91c2ffc7a4615d905ec85a3a7a470bff0fff8269c3bb217c69c91c20043e9609ab0fc0877c4175216e91311c35ac2b960aab1de14c88e10020bbb0f65832ac196208910bd08a08e2b760bbb046587b2c13560cab13e1c77c477870c0906584af0e10020a43065e822f414c60c4d16088336c15b61edb0b918232c159615cb0f5187cac3e3615ab0b15879943be20d5906048ae94182128c38ef982fcc3dc615e30bc58592c76aa0b6305414ad0e3e9a0c4304d982ecc3dc61fe304858292c10963b550f218bd327c870a43065e822f414c60c4d16088336c13b61723046582f2c3d461f1b0b8d879941ab21fc49fc1c2be4180a1e05068285c142b4a219d1dde827d444061fd50bf288a0c5d0634830f9b8a20c10ed2e838fa68310c173a179d055f85b945f1922838fa683594642a1dae9a41cfc0c101e0b0f1441c300c2ba216e51e0a4fc0e620616e50f5f821bc165e15d105628300c2cea0bf310de8578c19c209e30f804c40e3e9a0c431966822542d7a1ebd05d98a80e19061fe304254880e176e17af04978243c15be15d105628300c3cfa08cd052182e543f42267d046582cec19761f61127e877c42b560acb0b7582b6c189a0bc3053187cf4117a1e6d0ace82b742c3a17e9044c82d64473924fd84008290c3cc20a610fc787d2419b22e7d0f14824a4159e1de10fc08332c2d960acb0f6585bac15b6176b0626877a463792e7d843c8ee642e65267d8521826ac19b61df106268798414c61f8f0f9e87e143e920cd90b2e8fef62e320c830be989ef62bc61f8a9ddec7d843f42253d0424856dc146e08b70ae88300c6e7a0bb698dec298c16b121bd8fa6877cc17e617f3040587b8c2bc60be3060985e2c1a161653065982a2410f216a50f948220c5e7b167d05164dcf63faa17e50b3a877cc17e61ee30af1826cc13c62298929ec20043e9a08cd052182e5457da1df104d5856ac3b5608cb056587b2c2bb60cbb0b7582b6c2d960a3b0ba6831341a1a1da305e18298c3e7a08bd0b2e879b415ba1dad0bf485984113209ed0b0e87e0416b20d4111ce87f542fca2a210bb2826544f3a1ee519ae8312414921649061b824dc3d8a08d91baec766412d20c330f718234a66bb1f4d05ff87ffc3e0216e304f18778c10261ee30af182f8c18261e1304d9828cc1ae6158b0ee987c2c2d2a09d505ee827a4145a09210f62823643b32092906b749e762eaa089505398578c2b65239d8edb8577c2f5e090f05678300c2ba20ac5120e4867612ea1f61154e85dd43b6e15df194e4aa762eea0bb6994ec233414860b9515f685ebc121e1df105ba8300c2ba20ac504d5856ac3b560adf046582b2c3d9615db065d85bac15b60a3b0ba683134111a0a630f9e822f43cda1dad056e858742fd2089905ac82b3c483b08d90494821e43e6608b30af182f8c2ba616331df6c27a43b312bed86048242414c2174d16e282f6c7e2a0ab09cf6c2f6c598129ed852182e547eda09ab0ad58232c15961fcb0f9587c6c15b609b106268302414c61e630bb087cf43d321e649fb6c77c4495a2cc09bb6c2f6c7e2a09b09db6c20042ffe3c55185682594136e0c5f0f2f87d7c13020a9f0fea85f9454da0d050f0785dd465992a6d9136825d47889226d844a826cc2b660bb30f718578c3fc609d304b98292c2fa60a7304258e55411960c2b04d5877c44b221f3d0b2e8d2b413ea159f060887e843cc215990baa85e3c2bd20b0d1daa85c943c4a0d189a56c2d34495b0bdb0f65832ac408930ad8bff8a0b416fe08ff06bb82ddc10be09df0fea85f942eea32cd1808898547c5a088e9496c2334113a0a9d0ed64f8b6119a1f6104ea85b743e7a08bd0f36822743b5a371512c24d0b63c820be49216c233469ca0a429416c2004119a254d0424825241a9215b7047b857dc176e1fd50bf28cd342eea30111caa8232c13561df11966828dc19d2096b0f6582f6c5e2932cd8fa682fe4112a09b305d987b8c3fc6090b05258212c7e9b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16fb0eca88f9c187a0bd50be082044162a17c5068e8258a47cf0801052185c8c2e8a0a8d06a682f6c3fb61ecb05e5832ac2d360cb10f328314414a21f81041c8939c2f820bd49273c20042c7a1fdd0fe28240c17821f7897b3c2934109a2567153d820ea56cf0c150ffe87fb41906168b1ab3c7b8c2f15256784668290c3ffe35871ed385f1c17f227a7046582dec2e46174515538799419361ecb0655832c43baa08bd0f9e879b4438e37a784f6876b24f4f1f2b0f8d832c414122aa719e24f69e119a0a431496832f4117a1fdd0ed682d7411da17230f7482dec1196166a9553c2004119a0a430fff85f1c17f228c71d6385c8c4a4e1fdd0ed682d74197a096d0ad1833ec15f608cb056587d2c115624c69293c2004119a0a430fff822f43e7a165d0f3687d7419461dad0fe3827b419b221c7065887cac115608cb056587d2c18560beb0fc0820443f4216410ee2826e4144e0c270601879f43f0a1f491fde4c71e2bc617d290e3c7ffc3d220a510613879f47e8d3ac7840082dec3ef608cb0f6587cac2d9624c78658831443f0128c784008220454f635469fa3c7ffc3e461f5d0fe387e143e922693059c8ed545a8f27bd05994d51e119a0a4305ca87bac3fd6091b05bd85c8c608e0cb1045582b2c10560afb05b087d74197a1f3d0ad187f746881304784668294410721dd5045e87cf43cda1dad0b0e830743ef21fe10fe24d61e17761ecb06558ef0a530f0a4318438d41c2b760bbb0bdd8232c3d9615cb066d832ac153617db065885824678a2b6306a64c21e1486083b061d8232c15961f2b0f8d8f9ec15b60cb106268798c6789350785218dfec49160c090f048232c19620cdb0655831343d961e63064d87992440f1fff0ee38589c124e0b27045385a9c2b4e1f270b938bd6c2f8d37fb852187ffc74f61dc70b138249c164e08a70b538569c3e4e17270fea85f942dca32cd0be38a4b4117a3e7b046587d2c1236377b0658832ac3d960c9b05ed835345a620d0914264ddee1486160906a682f6c3fb61ecb05e5825ac2d3616e91ad98cf143cb216630fe24f9ee3e5615db0658858241a993a7b9d4a8a9ee1196248a993dc290c2ffe1fff05bf823fc19fe0a47044b835dc3fde085f0adf82a9c60b6362b1f898922c4616088f0604878241212163f0465832c418b60b7b0455832ac2d561eab1c8082b2c3d960bcb0be58796c19360d7b0bad879941a6a393b0efa8277c3faa17e5166d8cb34197a08bd05728598c41ca1db49c9dcc0d4197a242d045e484ee73b61df10bff8277c17f2177515a18f76c3d62248b04558232c15961f4b062d8796c1a6a23810604824242c7e26db057285b943d6a0cbe9eedcb12c18121f4b1b09826c273b7080104d58232c3e561eb10ee08f4aa6db716e5136dc7f542fca0894956dc233414860cbd1dad822f259b71fd50bf28896c15ca32cc946dc290c172a0b4d102d835325eb717e50b7287f5465993b5b8f5185c8c3e8a17dd0bae876b25ab70b450f4c85c8c14c61f3c94adc7c2c1459315b84d985ecc3dc60c130b7187b4c3e021621192dc34a42ed1225b8466877d41a6a17e51966876d412da3398982dc29a44f35205b84d188b627f373bc110f84be6e3d1a0d4c9bcdc7dec7201279b84008d8ac7236230b138d8da6c11961e2b0f958922c66c60cb10f58829045d3709f505a84da6e17fe09ab05bd8e40451160975178d82bdc12be0c7f0b7f82f7c7e263c2b0bf2834fa5e3721f11f898fc2a4e370bff0bff85dfc3efe302b0ef88922c1196262316f94e46e119a0bff0bff8fcac72023beb0bbf87dfc60561df1162587d2c3b9608cb05e5859ac3c76292d0f7485ba4197a08bd0476824743b593beb85ff8f8ac2bfe17470acb82bdc123e095f063f82bfc2dfe2bab0ef8820043e9a08cd06218290c17fe0b9516258770476560a610f308782412121f4b04ba827d45b8a094f04658f02c2d7e0bdf0b3587c6c19760cfb1be585b943cca0c1505e2879e42e460ce90f9185d2416da0cdd0ad185ef44d261dc306b182ff42e06178b0fc587b8c2bc6090b06458d24a575708010fa68233417fe09ab0ed58d2cc11961ecb0b3582cec2d961dc11d9587e0412ea15f50b2082f7c19d237cb0b0e82854182a1e9d0f8082eb471513f2b847d8c12c179617ab0ef84ecae7a561df11fb68c12c72013d2b8400826ac3b5608cb0f6587cac2d96251304d84f8ae15c621f114854d8ae2b763223046587d2c13562c4b0ef84f0ae4f16290b1be54d0ae11961ecb041d825ac5be5302b8ed58d2cc3d960a3b14964df2e100208cd052182ffc15fe2e4b04d5856ac3b5617ab1a598232c15961ecb05e587cac2cd61deb0b0d87c6c2bb60b3b059585b2c11f62c4b1c80877043f021fd10b20829042cc20ce904d8859e43cf2161d0afa879943d3a096d1cf985ae4131a1f4504d1835325c971df118258e404689608cb0fa58b12a449709b10b0485d325897378b04004d12e2bb6090906a68263473e5304b840087dec3d9616cb1bc5c77044415278b85ff8c88c7e2626e311858fc2c123e0aff0557834fc3faa2a8b0f5887cac119609ab05bd8e40451152a8b85ff827d42d7e15f90b728d22e568608949245c7cac7785388b85b18770a51171eb1065587b2c73d93f0b85718a4b464c63e43065e887641196280c9185c20ec147608cb0f6587cac3b5627c29485c20043b823c0b1496828ec3c761ecb05e5876ac3b962d809105c29843f013c0b9a598c98c3be20a6116e24e02e14761e3b0f6582f2c3b562ff38ee588e026fe708bd0f3687cf277e71dd113094afce2fa20ba90fbc48fce3dc6178b06414b7ce525a16e91cc087ba273e70bff0bff857fc3bfe17470fa38565c3b2e16f7048f8347c1abe0c7f053f85bfc3efe168f135987b942dca16bf143987c041a8236730beb8341413ea08011fc28232c3e9609ab05bd87e0472020a411bb68b3026ce71f4d0bfc85b4475461ffd05168342c7772170a9a39c5fe41442387395a185a5250e71f4d04f185f8c102615e30ff18304c17e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf90fa687ffcc4020d650b72826fc3e4e1f870f0b857bc3e7e0abf0ef78ca7c56861f610fd08b77c165e0c0504378300ce602083f0fea85f942d2a16210f8091c062dc629572d80c7b8c16c6178b05415cc061002380b05f085f843be21ecf04d5876ac2f5608d904948232c3d960bcb04ad8576c2b7616cb047d87e042cc225f7062788dc43e921f2304b48a55c11a61f010f7185884142a0a131aef588063ffe21ff0f638589c124e08a70b5387bec3e4e440195a18955c6bfd580185c98214c3dc60c130bc58252c800329ff1daa4fffe2dc629570f7182d8c10fa2bff8bc585a0a67ff1f1b0fad8576c51b61e649affc8e7c3e02295714ffc2d8c10fa168290ffc200414861f610fd08b9fc110a098506c287c1c3dce08ef0bf78587c3bde2b43136d8955c13de0be11cbf828bc3c0a1e650f8d8326c11961ecb0fa5832ac6a25397f8f3e88e7c2d060b631f3fca55c3e012e7f9f9f8ca7c5bbe0c05163f891fc133e323f0b174b1fe1a0e323f0fc3491fe10023abf191f8785c2bde1f3f055f821bc568626db041f82f842fc21df10f67876ac11b209290f6585b2c3f02166114cf8313c3e9209689d5fc7d9c185e172f0657820bc56860c0312ab88e7c3e020a8305b18a55a7e7f08cd052185c7c2ebe1e7f0f7f824b42e5a17c315a189b6c2e7e1df104d58232c2bb60b3b0add88dc42b3a0d4d151fc77541179323f9cef8b77c180a283f0543876bc18062f4e941fc56c44fbe0b710bb882e1c3c8e20ee93efcbd3c180609af0637879bc41de1fae96efc887c100135df8b9487744138139df84008e02c17c217e10ef88fc4c13561dab0bd58301411961ecb05e58256c2bb615bb0b65823ec3f0216610ad88fadc4bee1e7d06868293446e221d90f9187cf42dba225f182f876843c0e09070583833643f0a1f490662858647b8a1f98912fc7d343eca1daf0b9a8300c13e627bd06414c17e2b6236d71fcfc8e7c19060c0304d7831bc52ae2b43134f48e7e2f16084b0f7187f8c2dc60bb3134f4a67e11a61ed30f718304c2dc617b3134fc955c3e013a9f86828c16a553f2b310f954ca7e10020a4305ca878143be2362b1f89826ac2b5617ab046582b2c17961fcb0f9587c6c3eb615db056d823ec19620a410bb0859143cca361f05e18798c5f35361f852185c8c189a1f5d1fca832f2443f1df104d58232c3c561f2b06588a07e14820b50980fc20043bc223849ff7c2bc417e22697057c830143c0a0d050b82821943e62265718a787984771e1f610fd082984121217ff1fb78b1bc166e162f061785cbc195e08af0697827d4165e382f0497483be568626da9fb7c56c42ffe0a070b338303c2e1e0c370b078323c111e0d0f04fa82c3c121e1fd50bf285b9474de08f1196882e4a74df1d8d1a414a9be17c6326f8fc9823c244df17ff04fa8277a58df080104668290c2ffe292f0ef087e043e960ccb04e58772c11960acb0ae582f2c2cb6095b0aed832ec2b761fbb056d8296c3c760d3511978353416fe08ff05238225c1aee1fef042f856fc2c7e1df515a18277c4db62cdb0572832f43b6a176d0651827f2465f08cd052182e54189a0bc305318d6a2525f3cf71f174c4be3da60c130bd94f8be2b6217ff1e07827d47d6e282f04d7876bc18de17af0fd7821bc705f2b431b6d4a0be180638cf18e7879f41906084b0ff185b4c176625cf0fc782b3c19b21f491b4b4973e2dca2f4f136d82e1a639f083f056f87e1c3c2e15ef0f9f8267c189e1fd50bf28ad0c1aba169514ab8f262719f3fd7126b8bd3c189e3bd70f674bd3e2dca1e7d064185e2c10961ee30ff185b8c176626db12ab8285c2d3e1f0098a7c5ffc3ffe1ec70ee38589c124e08a7055385a9c3df60a27061385f1c13ea1f27059385b943cfa0c0315a18320c4aae24349dc7c20043cc20be10bf08e02c3ec21fa10530824243f021f4b0b658232c3d96095b0aed856ec3ef63cf7168748a3e2ffe164f0ae7859bc3f0a0cd90fa4833141252096904698334c3dc615e3061985f4c10b232310b8c4b43e2ffe25f704fa8223c741e08ae9887c233414860cbd045e87f74187a344c9d07c56c42ffe25f704fa8f03e148e08970ff7856fc2c9e15cf0b37833643e920cc50601824a412d208d30f7182e4c2e6608f10ae8821e24bef08cd0521877d41a9a098d0426877542e461f3d0f918597416ba37a715bb4f3de3e9a0c49052485924186e0b370f9b858dc126e0cd90fc28331476ef33570b0c4adde3e9a38770f4782c3c2c1e0c8f05fb87fdc101e17f70f3e87e1418061f59064185e2c3f161ee30af18242c2fa60a2d123bc2b242e3138779feb89edc185e172f065782cbc2dca313693dbc7d3449ae30b71f5b886dc1aca16e50f0b87cfc10de2039050a8efca436f3937189b4fade3e9a0c43042e82afc3cde1e4f0ee7879f418060929066c8331419062b110ecc4c2de2b620c43064282a142d0a174f04d78563c11b20c03049487d242e32327505dc4e4de3e7e1e7d151b4c4de3e9a303705b287d943b5e0c03146187ed2546f15b1062187fd4181a0a0d0b9a82d542be60be30b394c0de52ae2b431eeb4ff5e2f5e1f8f0567824bc77af0929066c87e143e922dd69eebc955c73ad2dd784b48d75e2e3225d798e38334a73af21d7068387d9c3e0121d78ad88935c3e0236d785888259c16ce0ce7066c87d24198a0c0304948b9f249af15b10ed08781c120e0b070fc2833643e920cc5049482c6466af3dc50ecc48d5e3dc615e3052587e2c76a925578b1082854152929578b718778c3dc60be30bc58792c76a926578bff87ffc13ee171f0baf879fc3dfe0cff0ed382dbc3d5e098f04fa87984137e1fdf05a785b943cfa0c03066c87d2456860c83136d8212c2e7e1fe30bf085b4c3f9e36978494825a24d2f0a430fff8c9ec13ea15f505718bc5c18461da71f898922c74f608cb066d831325e2f0801046687ffc172a29871f898771c2c4e092705938229c2d4e15a70f9385b945ece3e7b046587d2c18561eeb0ff58246c2b360b9b0fcd829ec16f6) (ReplayFast.packedGroup 6 0x176d04b6832f2e0e308cd0bae832f416da0998bfd8c2004172a09fd1a16856d2ef6309c123288234acf6315db046587d2c18560aeb041d9cec63f4276b0a9d8c7d542fc21f4f046c824a4198a451132d887c02ab635c610fa5596c617fe16210bb48234c3dc60a13061985ccc131609c1042c821e42c2a17fd0eee5dac6100208cd0fc0830442cc215990ec787e1419b21f493dc8825a43c524f9105ac82eb4107a1dacaa58c300c2eea28c315a195444cf8209ef27989fcc4131a0be12a905fcc62cea6bd10ae897c429e630a150f805dcc612ea09f50b77978c43bdd7b3185ff92cc47f3616fea598c2ffc2ffe1fff27e8857fc2e8e1597057b8247c12be0c7f057f87dfc134e168f04b782abcdc62097504fa82f7c2d7e5e318b7293f02dc63080136288300cdec20b4d04c68200417fe0b950ef8826ac3b5608cb0f6587f2c3c561f2b0b6582ac43ec20a410bb082d443f02301f0bf482cd41a820be1069f92a44d52217e535e853f46119a17ff24e8824b42e5a55d1067f56f4646020b0ab5e8ca30c3f6a0935047982bcc3dc60be30bc58792c19060c7d1daa557468ba21df0b2e8cad0ccf8145d184d58232c167669d18ace9ef0293a317ff0fff93d443d8e1dc70b138249c114e0aa70b538569c3df617c705138309c164e0a430fff8300c2eea2b432a888c53ccf8217270ef8826ac2f5608cb05e58576c11f60b4d0ba6821342e461f23044687c9c2dca6fc0a7a8c2004d8a26390aba8c7f542eea5d510f729cd443e022b4329085cd463e9a08132a888304c1006295aaea8c7d34188666510f8085b8c3bc608132a8887b8c17c60c130bfe8200c11161e4b0f858770c145a0c7d0664879742cd96651840a8c40a8ca31ee305095e94619b21f4904b485ca43e024f910b71825742cda1ee304455b1463be215ab056582cac6d8964518fa68310c2d7a1ebd04de8353c3d7e1f850fa4833d412722d4706415be462c2a0a2ca7c8c7d342e521f29125459e463c2647918f7185b8af72308d3066987b8c2bc609d30be98fd22c723449104ba99642fb230a3b2ec8c7b2c46416d918466822f4197a083d12265964610020b950ef8826ac3b5608cb0f6587f2c3e5616cb055887d8414821f810bb08c07c1a8217e9354885dd4121d6a918bba92a463b6e17af06c38205c193e0aef0aef82b3c11b20929066290c443e0144918fa685ffcf0220c490524859241aee0c370f9b8af049e215f118f3e85b949b814f11840087cac3ec21db73810827d415620a41180f824dc11b20cc51bae50c4613c61de30af182f8c14661dd31df6554462dc65b013308514462dc609e30ef187b8c2bc60be30469828cc3ba609690ecc87d2413d14e11a108948443e026611862185b8c3bc61ee305f185e2c3c966410a908c5884c42308150b4a50846188609b305d987b8c3fc60a4b0425990463b86441186b182a0af02317ff38f082dfc148e08970ff78217c2b7e088f0b37822bc180665e115a191c04cf82163f0ef8826ac3b5608cb0f65856ec2d961f610fd0820042fc20be1184088a3acbc317ff04ef517863d960a3abcf0c7d742eba69e18b9185f743b5971e1840097f04d8c217af04978361c102e0c9f0b6f82bbc2fbe15df04878300c518647012870877c43b561ecb0b6585f8417c20acf0fc08236412520cc50b3087c043f1e1dd10fa48b9f2a1c30cdf3cb093d8413ea5f6185a69bd86578215daa7b0c2b7c3cfa0c830bc587b8c1496174b15e08310c2bb615bb10ec835343e7a23710b6e87c8c3b860d630ac685b143f45796184c68ef049cc209f5056f879f47f064dc10f80889143ba21674a730c20043be209ab0ed58232c3d961f2b0b6582ac414821f8106a090c8284c309d306198efb2b8c308cb0aed5b186100215b104668310c148668212090877c413561dab0bd58232c3d960bcb0f958576c2b7670210b65828ec11f609f50fd082d341562174d04c6825441a1a088d0fc08c07c2e460d4105f08298c3e7a165d0f36876b413da50a1265098a8489420a850b4285b9c2f620a710607826bc3dde174f10248300c1252179305dc8578c3e6562a18fa68359416ca169f0fea89e72994315b1062182834f0420c3ea250cad0cfe4243210f728300c4db61faea850c56c41742782105c35fc862b620c432d9090c84141a0d17061f8d1543faa2a20ad90c7d3418861ebd0601828b419ce3620a190c56c4518647010f8082c443e220c74aa90c2004169a15db05ed8232c3d961f4b065587e0414820ab0a090c7d3418861f9d055f827d43be2080104d5876ac11961ecb0f958576c2b7616cb055882d342e9a0a4104c683434111a1f8105f0878fcf0431fd50bf28a882d0430b3515e09c08610021e2b0f9597b04503e0ab0afe0caf04f7816fc18f3e8fe7a9f83239f0601879f4190567c18fea85f9445317bc18521856ec117a0cbd10ec8298c3baa1df10626856ac15960adaa6e0c56c4b00249c134e0823c41a221f11045a5a7062e1a6f40a4e0c7bcc13e61ee30af18292c3f164000af60c7d343ffe60c10624829243c920ab7043b827dc3b8e3a9f061b8ca7c17f20b3716ef879f4180a1f3706018320c2f161f8b0f718578c2e660b3305dc82094127160c1bd409dd04a6817f4186b18e22abe83329f16ef5bd063cfa0b91065a5dd061486098506c28227c141e0d0535a0c799496831f1b1a158326aa6831fff21208281c2cce0c0f0b878583c191e17c704c782c3c2dca329f16ef87fdc15f20c050f3e8fffc5686080f136d8300c1a1e0c830bf085e2c2fee1ee3066285ccc3e021dd10654821e284831fff0682901042e3e175f0f3f87bfc3b4e09bf0b728fc4c2e7e26db15a1857e44dc61eaea020c7ffc753e162704938229c2d4e1f270b7291604568626db39c085c9a970316a505415ce06678208cb0add877c4fb031dab0bd587b2c17960a3b047d8a4b4621d45818fff9e6063df2418105135a60613561dab046587b2c2cd65680a0c0ccf041196166b0ef8876ac3d9656818b65828ec8d03292d1ad95ea0614d2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15e305995236610021721065087e02c1b308313dac503663e9616cb0ee58232c3d960bcb0b3d87dec3c76393abdacc2424b6b317ff38ac8232c3e9633311d4f8223c9ab20bbb0f65970229ab3213b0602820043f421e61053087e043ec21de111475c566119a0a430bff87cac3e361e9b0b2d832ec2b760cfb21cc8ea7c3f421e610604878243ec2088f0b27826c415621f85066c87d242b4a0c0516258fcac451e0ccb0b658772c2b320acb0f6582f2cf72216eb0bb5878ec12d21de90f1482d64147a083d0b91876b4db22096d05ae8568a873315b106218290c2ffe08210b50822846662088f04ef969242d961dcb0f6582f2c3ef61e3b3c8c9d0643cca4319046285c8c3e4677f10b2787e1419b21f490fb48234c19a60ad30b6987b8c2bc60be30ff182e4c3c66173304858292c16660ab304258f4043b860d630f5282c24d6321fd90f1c824e43d2217bd0f3e82ed4197d6b198fa685ff410f21f030f948bcf2863308cd052182e5417861663045e87cf43cda1e61056e5e46618860a430bff85e142e8a0d450b918593c3b460cd90fa487da411a60cd30b6987b8c2bc61fe305258224c1666084b0ee182d8c18fa1683059c833d43f2174198ad88310c2ffe0c050b3787e843cc2164f0fc2833643e921f6904698334cf7221ee30af185664198a092905c985ccc149617d311478f4042e32170906ae821e42ffa1dc2a6f4de7a43d2e161f0fdf9a9a49ad179e98400985a4c1d20891064882a443de209f104cb85a0415ce0c050b5887cac195608cb0f65830ac3fd60b7b064d82f6c17760b4d0ba6913a4148617790f328318c13461722a274c290c3cc61dc50b91830442d4650e98eea87cf2c1d3080105219a9a4ead24d6904c2836142b5e0c050f3287c6c193608cb0f6587d2c1956333104d887ac414826d698be887e029ad30a112cb45d5a61486160d053785d34180a5fa8acb4cea7c84126ba9060285c14f66161698adc9d9a42fce08ef05cf9a9a4b4d17669be5494ea4d4d21f2f0517969a61a067028b534c290c172a1e052fd482d342e9a1e0d2dd482bc410465ca90f8d8226c193608cb056587b2c3e9608db06558ccc43d1a0d5104d857ea6100215db05ed8232c3d961f4b06558ccc4e9515ba9a1049aea6e6e2333139d4ce76c3be153a984008290c11220c91054887bc413e209970473878142d621f2b0455832ac11960acb0f658336c16f60beb055d8326c17b60bbb05a685d34a55217230f31821343cca1645119754aa6148609a3055182ae2f9530a392254572a61486098506c287992e95309b10f5882904d85144a984008290c1a064c290b0687834121a0b230f8b821fc2de21fc30ba68576c3bb60bdb0bed8232c15961ecb0ae587d2c1a560b6b0415824ac19d61e1b04cd8796c10f60cab0bdd8ccc4a4525e293094822043fa25520b094c20043f020b511762578a610020b953914829043f025a490bb0877842d6a0be93838827f2e4535a713124548a610020ba50fa287ac42cc26c298ee087e0298536429063382adce0516429a0e4900a4e0521e1f0507920a62d427740b814d0824bf123a9f3024500a610020891064887bc4132e168106788799c1a0a16a11911826c43e5608ab065582aac11960acb0f658572c1856083b05bd8786c19360d6b14968ab6c621e1e650b7485964182141c985349be24ed920c170b7794122ed93080105219fd24130a0d8505c287c1c3dce15e70f0f87c7ce0121e650f8d8326c11961ecb0fa5830ac15d6083b06558ccc43d6217510fb087704a76273b0bfa4de124a092080104668290c122208910b48857ec2e2e09970fcb83204c492088d37248232c16f6172328a482d343bb617db05658572c13361e5b043d85eec8c91514984c69c9242c421775060190c82dc9308cd0f4d8596c2b761fbb2324d6924a61215b4ad24c2334172a21c505f25c926109a6ff10b0b58926119a0b950ba68776c1596099b0f2d826d43d6a0ced05f25e126a09209110afd92024122d7049bf048310aa0935f893024c77c473b615a5380457e2616425ff0b7c4c33c415e26c090ba683424b7125208bdc4c7b2c5a615b898fff908243d8e0927045387a9c2b4e1efb3c4482634b91245890646920243e4d458986218290c3ffe174d0aed8776c2fb608cb05658572c10760b7b04158796c15f617bb0b9187c8cefe21fc73e4487c9c3cfa0cf50b7290422f91316512684572263ffe084d0b9385dd4180628c30bf29fcc2f1131fff05a68576c3bb617db046582b2c2b960c5b041d820ac13361e5b043d82bec2f7648090f93832342ca24d09318454c26d0e209fcb184c23341a6a26853fd8833b413694d0984008233414860b953bf882d843c820bb50651833f43e7a6bf1065e50426f4a27e09846985b4c3dc61fe305258212ccc131dc32304c358c2d057a09a904825d411620b310eef8ffbaa4131fff059390826d8127c09848485d32b8130cab2c045b0262bb60bdb046587b2c3e960cab19989602658960c0905585202619ea5e30b804d4dc411624008b004c7f54f3e14009840085704bfe30a112e785bfc63faa17753cf85dfc6119a1f5d0ad187cf4197a096d35f8c20743b594bf18af185e4ae7e317e51c3954fc63f0a0cd90fa487da411a60cd30f718578c13a617d30af487862f3e34ef105b1831f42d06178b042587b8c3fc616e305d99bbc6a4221f00a778c7d3418864e110bfe8200c3b860a4b0f2587b8c17c609b3058590bc63d2a7cf18f72828b2b9e308010bff87ffc3d8e1dc70b138249c114e0aa70b538569c3df60a27061382c9ceee208cb0fa5821043f0177718aed82d34131a0c030bba8a30cfe620a1521905cdc6bb2216caa9b8c290c17fe17ff0fff9ecc4110a0b850f8387b9c156e08ef0bf78207c2c3e1e1f068f87c7c113e1e270507828bc2b5e773133385d9c668220ccaab38c25742e3166718b77952c42ea27270ad38c2004119a78713fd85c9c610021f610ee094ec413de67b105a68263418061775146185f942ce978718f20856d4d0e3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc115f985ce4196174e58400826c43d62094136145e39617fe09f53472ce0bc2d7d48e5840087e04182209410ee29fd963fa20cb0afb2c290c2ffe089d1496830ec14761e3b056587b2c179609bb0ed587dec3b9639012e54915943be2160d0f06876fc3c6a0d4ca2b2c5bc4e2c979658b28826c2b2cb080105e48294445c971658400859043c121f810f32999941486166311c0877843c7966658b0887cf28ccb1695044a8dccc3dca7350a532dda9418857265860194996aa221f00b132c5f9468e54265862185a4c3b261ee306098242c14960c4b2552511963fc61592bc32c2f04b0cb1f8106088332c15960a2aa832c2004119a1f4b041d87e043f521daca7d2cec44193577a58b8c82c643eb215e8a3d2c7ff414597ba5866c823243ed16ba58bff822bc13f26ea4a9d2c56c43c426da5047882344b1b16da58f44858c415a21f00aad2c26443c6165a5849a829d28b4b16e30ef18204c3dc60be3060985e2c3c961f0b25525fa96136216510ef85ba962ffe6f2504575da9613660bb30f7187f8c12160a4b042592a96f94a1dc2b952c33643ed21769046493e42f94b1f4d05b182a0c2d06080315a655296d4d25968b252c318416a944a58ef087e02f14b0a430f3197d82d14b1dc30f808792ca14b0be30ef15829614520998a052c236412521768af92c5bd42bad6f258bff980142bae51250bea858d42c7e09df31928ad0cfdf1732585b1831f42d0563258fa685b8c10261ee30609826cc3e1655258f4a85a543dca1fe505165649610020c0905309b5a419615125b1a297894a449412596258ffbafc4b0b311ff7578962ffe7c390f308593c99f20d5d046985b4c3dc61fe305258212c76a95225bd62820042ffe0b9519e08232c3f9608eb0b0d856ec46421ecb0b65857ac18360a3b041c933143be215ab05d585eac159615cb05e5826ec3ed608fb2b62822043bc20bc105f085d8417d2163f26e29671413bd4dc584668290c55b60cbd383887d74d3c159c584668290c2ffe081d0ed6878f4c012707104318598c2cde0ba505bc55b162ffe56052bec8593af58b33c10465856ec46421ecb0b65857ac18360a3b041c91314998b39010ef89531611f60bcb0bd551316100208cd0bff822f43e7a165d0f368277c3b5a09ed0b0e83074e68a164f2b0282f843b82163f3004859bc180a1f78b9a2c33643e926838b1a2c3504908a62450fa68310c2ffe1fa1119087b2c2d9656050b2787e1419b21f49267c8234c19a67b910f718578c1a520c3304858292c2fa643050b8c8357412ba1dc32922c277414596245be228232cb0897c458400856ec14c27c390fc0859742d961f3d0f658de6ab08b08010fa58882a908b17ff0b6e96a1417e2568537c2933e4b5716f858ad887d34119a17ff046987b8c14260b9306198242c11e271850ed682eb4145a08a92cc2858fc2c7a15cf046c87b1411c20858acc2c33841a2a09d104e05c6162ffe083d0fee8573c2c7e08d9069482b843d8a0858ab42c20043c760bcb0ee58882ab50b17ff3c828234c19a61ee30af182e4c13a60c3304858292c2fa645050b2787e1419b21f493ec8856c43e9a08cd0bff98c14145a0bad04ae876b43c3217190fee857a410c2163f069482b8410b21ec5047858c1611524305862187d843f427b910b8c821641aba09c50ee151416e6e25604bc82c7d342ffe4cf90b279981485f27cb905168242c3dc609b338fc9d81611b2325aab02cc204100166058bff9bce4115215cf051e858f42c7e09df068a962e43dc6168b052587fb41002308106218290c2d961ecb0fbd85c8c3e4650058efe8770ac00b1f4d0bff99ae4a9f2084504c887a243c6216930f498564c3dc615e30ff185b8c3c66090b059985b4c17664cf90b279fbe4adf21f0106a090be4f9720a2d379c9c7e62b9e163d0b1f960e413bd7ef98bff85f542c6a163f37788277aadf31f010fa68350485f26c7905168332416d21e390b9487f6285f308010f1d82f2c3b963080a67cc33643e921f68aa7cc7d342ffe56393b9c987642c9e69b932dc901e41a826f7905169f644d8f16f798fa68310c17fe17ff0fff833243ed20b69065282894124a1729066082b043d8216310b4987a4c132615930f718578c17c61fe305c98294c3c660a4b068982ccc14e60a0b0fb982ecc7a020a890fec8318412720d7d0bd6821b412fa0a950ee187c342f1a08350baa5b1e6119a09ed0ed685d74578208010add87cf472021f7b0b3087b2c2d961f80a03cc7d34119a5db90516827b43be209ab0ed585eac11961ecb05e5856ec147608fb0ed68e4042eba1f3caedcc33243ed20aa50b3e890d42d0565b98fa6946e4145a7d913e5c5a6e62b620b0b395c8d882a37317ff379c8573c2c7a163f3b5c90ae413bd76b98bff9e2e413bd66b98bff82fc4ac725ab98f308593ad57316890668858c2e573553905f185a2464dd42b98fea90ce2f97308cd0bff82eb419921dad0fb4820f411b215cebc5cce0d4b17317ff0469826ccde7215cf0b1e858fc3faa1fe50b4a5bce611b20b290bb45dce62ffe17d50b1a858fc13be4339359cd44e43e021fe50b718ff842d294339a908826cc94720bb2b69cc59b43f1615e30645554e612160b0b0f7182f8c2d261f930b1887d447a0151398fa687c042dc608130f718304c13661f0b2178558e619b21f492bec87da411a616d3251cc7b8c3fc60b930ac99136284731f853c1c5f0e62ffe1fa10f308593c3f0a0cd90fa48d75c3ed178398fa485c62b0731fd529085a0e63ed21f4d04698334c3dc615e304858322c145a167d0f72859b2afb30cd90fa49c7628fb30a4336c8828f42e456bd9840085a74160a40d9045e832f414c21f8105e085ba42cd60d6b04658572c10760b7b04bd890b293b316890f185c7663ed2383504695876611a616d30f7187f8c2dc60b930ac999362adb30d350ada59b6618861f85066c87d243ed208d3066987b8c2bc61e33052582ccc3fb21dc3063e824e2a9b308410400593663e0244d99e809e3663ea258d98b44858c2d1b3) (ReplayFast.packedGroup 6 0x1dcb1c80972a44702564ca116c2ffc14fe66350571820ecb8c26e4caa16c2004119a0bff3be6876b4525a161d068f833a42cd608cb0fa5826acdf9b1df1053091292ef9b0801041d828ec3c7608cb0f6582f2c3e361dab0fbd8772c72021de12e548b602db9b0bff24e68232c3e9609ab041d998d4525a0d1f11c052736119a166b0f8d8576c16760ce90b0e876b43d3a1e3b05718c0ac17965ca937268bfcad59b08cd05ff95934cc6a1dad1496858742bfe1597057b8247c1a3e095f057f834fc19d23a9f0fea859ac2fae08cb0bfc826ac3be20bf1248a9d452ee9b0bd3198885e62ce9b37330b4a51d3663b21718bda6c2004cbc2624d0eef90d34a69b0bff149682f7a869b083b051d878ec11961ecb05e5859ac3e3615db0ed587dec3b960ce91c8082f04b9521f810530877c4dc9b0a430b06878341a99564d8400820ec187608cb0565859ac14560ce92926c2f041821624d85ff878d417bd7c4d840082984f0c96c4d840082334148617ff05ca85d2411d24ab5062e85974b9ea0b3d1496834f410760c3b0f1d8232c15960bcb0fd0859042d321f610fe587cac3f561f1b0f4d8576c197615bb068d82b6c3b961f812d24858a42ec25ca9056e8350417c21de10f22965942de2090905e1879943f8a08c50adc9c034c21a428d2c068277a951b0bd30bc585c64164a0a82a146c5ffcb81a748d04ba85d34be49748da30685ffc841a1f4d062187f54d61a4f0d368685af43d7a0b970feb890d42ff20c82a786c56c418861ff505068345c1aaa383506395ac362b620c43064287a142dce158f058c97436706a0bd2b686c5ffca41a1fe53a06890542ffe0c4d06a68575c197e17f90b7289ccac21b1f4d062185e7410ba1e4f0ee787d643f323dc5048c518362ffe085f0b4f8f3643faa098d27fa548362ffe7c0d2106d60342c7d7c0d8fea9b032b81b24152dfa5b0362ffe540d3a06d6034112d540d8bff9a0342ff215d72c06c313479b1680d920a9f35493e9700d8fa6829242c9209370b1b87d6466ae0918a7fac7d341aca0b650bb28225440220ad4adfac56c43b420ba10fc382e1c3c0e09070b7287f543eb20955048c879cc18260832a2fac2a2411e179f586398302c3e1a1754a4fac5b5c12ae1e570b7287d64a5ea090b068587b8c2bc609b3063985d4c1466089504aa87aa411aa0858a97ac7d34145a7635053e9b4e2b9eb0bff0bff857fc2e8e1597057b8247c1a3e095f063f829fc15fe1f7f3b5a82f7c17fe6eb530da834fc3faa080104668290c17fe0b950681931d411961f2b0f8d8576c16760cbb0f4e8237419ba09ed060e82f0c3d4616a30ae4827243cca0aaf0afc9c9d43be2301f0ad5876ac9a2a0acb0f658770410360d1b0af5964543f89727585ff82fc4efaa17d73c729d394ece2094ca63ac233414860bff05ca87d2c13561feb066d820ec3b5a09ed060e9f6d4155e15f934da85f5c8dca78e50455832ac15961ecb055d82f6c11ba0bc30b5190ed6189a094cbedac2ffc172a09c9066e82aec159608ab237285f5c2ff27cd4b4dac2ffc155e1df105f89df52c36b7eb520dac232c71257eb585ca832ecd5696eb585ff85dd417bd76b585ca8e40419c60b7b046e8232c19756ab58b4c83372956b41d5046587d2c13560cdb041d82dec720266352c5a952d617fe17ff0bbf8a4b43efd58b584008233417fe5a3505e487e041a820be1229a857fc2e8e1597057b8247c1a3e095f063f82bfc2dfe0d3f0ed6827b417be4d350b7a90f542fad4d3585ff90f542fae17f93a8a514d6119a0a431496878d414ba0d23051187cf42f7626f10ae585f6c189a0d4cbb1ac7d34c62a0a2cb31ac2ffc10fe292d053f568d6119a0bff3eea8a4b43b5a15ff0ba38565c15ee091f068f8257c18fe0a7f057f82abc13da0bdf0afc85dd43be20bf105ff90f542fae77d527eac8e041a7d77d58fa68310c3faa4915121a8d884145a167d0b418358c16c668a4a1eac584460b57dd584008233414860bff052e8248c1a4616ff0f1a87cf43b760acb043585904c3ab29690b145075617fe17ff0f9587eac3bd61f1b04ad8576c167615bb0fdd833eca9aa16ff0bbf82b8c3c6a21f0be6ad8994ea295cd5840082e542c820c990bb05535617fe17ff2fb2857fc2e8e1597057b8247c1a3e095f063f829fc15fe1f7f2b0a82fc417be4d5504ba82ffc2dea0cf50beb9e5942d7d53558528826c2c6ab0a4305e2829e42e461f7d055c53556119a0c4305ff8340c3d3a09ed040e8287480aa08a50afc87be42ff20aaf04b785f5c13920a510f2289e6c129e0cb104d885f54146a164d04fa834fc3cca16bf0bf2829e42dca0895055c82ecc2f7a1efd0ff189a4c3e46084b0ee182ff42e05405585ff99e542fae279b051a834fcf1ca2044b3cac200414860bff05ca820c4d22a4e950bea87f541a7e1e090f308242417c216290fc08332c2d960acb0f658216c3b56179b0fbd8765472020bd50f329425459814e9584008290c17fe0b952f8a83504922a1f81069f8332c2d960a35056587b2c10b6179b0fbd878243cc209090eca8e4042c52174d05ea87994a12b1e630b9182fd415fa15a2af8ac7d34486a3621051687b9417fe1e6104a792c543f7a3e7ea58ac5a0c16c67d14a98ac2f4c2e31631594ff829f4fa2b0c43134999822da2b0acb0bbd53456b0ca0800ba8ac7d34568626db0f8087b9471515915841c87de2d22b1641040052456102a0a210b4a826cc17661ee30ff182e4c2b2678d91f3855856100208cd05ff877c42b561dab0bd582b2c3d960bcb040d8346c2d9615eb051d823ec3b5a3901060e82f7c2eea4ee50beb85fe4efca2180b00ad199494ca17fd210857f962ffa0be327f2c792c3b8577e584008290c17fe0d4104408c07c3b820be1069f967948bca09a528f282f143ef217230f9c8568c111a68e4a2f2c2ffc11f271e4acf2c2ffc10721f7938f2dc99412dd51e5862182ffc3f8a096f0ed1916943e014ee585ff89e6c146a0d3f2372c200417fe74e53c72857e43df20aaf04b782f243f02))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f5041f8ad0ca1794dfd8acc917f4b3fa65fda16e8585a8bfb1fff216e85c9ab3fb0bff0ef08284482fa5ca90f32835643b8a487d0fea941f4f0fa557d39be96bf4e0fa096ead7ec290c2ffe21f10f9e822f488fa60bd0b2e85f0c3f861f2329f8956f4f1fa4ef10b375e3f6f3d209f51fca88cbc19b60adb0b6d87b6c11960acb0f658572c3e561deb0665827ac2e56162b2472830e41971737d852185ffc2f76362b0ae5858343c1a1dbf0bed83532aafb0801065d82aec11960acb0fa5834ac11561f8105209fd9282fb08010fa687c6c11961f4b04d587e0414c2547d3d3ec7f54c64a1f012c1c826cc2f661ee306098242c3da67ba50bb4822a41459547d851f827bc3be1447d90f8961f2f0fb707d06ab561f6119a0b951ad4521f63f5e707db19e9ca92a0fb1fd5319292374dde2168905d987c043fc61f510ac9858c28f7b1f4d267c99b6411a616d338248358c3dc61fe30b3e8242c10960a2d0efe82a0aab7b0d2f041787f549de179bd8f9e82074197969bd8521831342e466d15056d586f6f9ba1faea0dec290c2b7617bb04658572c19b60a9b1db159af62b6242bd355c823c43f2650a5395ec2e4c3dc608d33df650af62d2615930f7187f8c2dc616d33df6552f616ba449d065e512f63e360cbb0add879941a8a1dd53cae542f62dca7f9cb05ec233414860b9518f257cf63faa632533e0826cc2f661ee306098274c1866090b0f6999072e67b633d205254cf6dc7a0800b19ec310c11a616d30f7187f8c12160a4b04259f2943b8617fd2208564f617fe1fff1c8082b8c3ef609a70beb87b2c2d963330b71ec7c8415421f80bb1ec2b5cac7b1fd539f8598f6180a17050f0283414e0116a3d8f44878c2947b671d0fa65c8f6187a1722a91ec78ec621d623d852182e543e361f5b0add879943d1a1ea3065e590f691b2228114965e0f63dc6090b05165a0f63e9608cb0add887c481b1603d842587f8c1766772cafeec2ffc3ffe67dd04d3830d42e4d67dd85ff878d4146a0d3eadeec2ffc3ffe17c70f1a85a3aa7bb0bff0fff831fc3c6a08a6aeeec2ffc3ffe1e2131929bbc413660bb30bd987b8c3fc60c130589825cc131615930f699efb4dbda1ee1056a87b543fca0bdca36ec7f54c5ba5add8b719cd44beda72dd8f7187ef4cb5962dda44e8310a85bb1fd53f8e5f3763faa5eacae6ec56c42dc61de30f7182f8c2d261f93047887a24d1bb09910618523763faa4b1cb86ecd59c172550dd8ec99099418260d630bfe8312c15054f5d8f298234c3d920b68b3aec764c84ca0c1306258d552d6bb1f4d0b718204c3dc60c13046987c2cde726d5dbdd2828b29abb2b43222e5d5763e9a16e304859be443e01795d8466822f43e7a1e6d30d65c576148617231ed3905768bc21f7abf2ec5ffc142a760512ab8234c2da61ee50f7187f8c6ce6160b04258d5543f19525d8b718a55c3dc60b63063e8affad8bb1fff0f808278413c615e30b89511763e9a7f9d0f729c174ce3a1f00b82ec2854ec0a0d290b689dec2ff3b1f4d14cf99e72df3b1ef5390e82d32ef3b083f2bcec5b948801679d92ab9bce4f74a24a8adcec7884814a4b9d846985b4c3dc61fe30b7182e4c2b2653a4b6cec7ba42dd217c905e48ba02cb3b1e65046587c6af33b1f4d062182ffc114a0c2505fc8ec8c2d1e689d05d685fe42fae09f50b5f85b944db609b305d987b8c3fc6090b052585d2c10960a2d0ffe85c0c10fa1dc30f6e856343f45449d8466825b43cda15a2b44edb134df59489db04e8590c94ca772cb04ed75b4c029409d95a19ebb2fe3b1f4d0bf28ad0c659a67c10f7299c7610265511060987ff452b56b1da7d287992963b15b10f10877e4c64a6ef104d9856cc176617b30f718578c3fc60c1305c98254c14e615930f699ffb411e1611d847887a242b221e30af0ecaf042cd56e1d84f185f8c2bc61fe305f985bcccb497a1d8fff87c04cf220920a50ed5db43d61721d8aed82f6c2fb6421d846587b2c2b96083b05bd879ec2f76393ab20ec7c043e9a0d290570835a43b32085904f48577411920a2cbff6c7a242c621e3104c887fc42fe21f01056092fb2f7db76050f8056fb62c626bed8b6887c0297db1f4d0bb482da419b21ec90f7287eb42ea96ded840a82b54198208c10bb4917b6194a1630bcf6c7d843f420ad5126087952e3db772d0b718278cc64a1ee30af1831cc1ae61f610fd082b542e2a1e54bd76c5f944db60c030b4a85b948e0228c30f80939b42e820b63053a82a0c126a178b0f71823caf1db0cd90f64563b6f94a5f6cb476c7cac155608cb0ae587d2c10760d6b234057db618861de32ff295442eedb63252a3655db657821f2ab3b6c7cac155608cb0ae5820ec1ad6292d0f7485ba42b921dc92832575b6102a1f00b6b6d401414594d6d8fa68310c3e02362129328778c145a0be30efe93f92e2db1f2b06558232c3d96083b05dd8a4b42e794e6d862185f9456860c03044a8a30c2dca1f011df9877442b1a0a750ee1824d43c960be30579531b6d1b215b2ba36c76a43b59546d98ad9bbc2c8db090b0f8587b8c182609b3040987c04a422081533a68595aff5b3bc1065e57eb616fa1682b7d6c2ffc2ffe1747063f829fc2dfe1f7f36d69ceb4a35a534cb9d6c23342c22542d28d6876b413da6accb6d6c28d41a066dccbad6d16b4e55955ada0da856eacb5b0b6315ff516b610020a430bff8348c2efe1e353196546b6ef9a564cb0d6c290c172a1ea3056e57ab62fca2b433e6a85a543ffa55111b9951ab62ffe084705238251c3c6a72ada2568a4b2a55b0bff0bff962b4108e0a4704a385d1c525a169d0f1a912b6a85a6dcd2b26562b6f69a16113856522b6a49a0800b856d82b41a06672cb056c5ffc103e1dbf2a5a9df347016564cbb96cdcccc4221f00b396c200414860bff2116978b4b25a0d230b7f98cb615c621f10add82eec11961ecb0fa5826ac12d60ce905e08b602b25b08cd05ff9b734a85a1dad1496827b418fe6accaf16c20ec14761e3b3be68232c3d960bcb0f8d876ac3ef6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b10fa68310c3d0a085d2cb1584ce2b621f4d062185fb43d8236210f80828b4468216e30ef182e7410ba1ee305f185a4c17a61f93355c823c410c275c2a619c7d3418861fff041685af43d7a15a711f99c0ca90676ab91d805c0ce2dc61f012de99d8142fc217ceafe9c56c42d821ec10bb485b4c3fc615933c6c9bb4ab7a72a030b695af4e3e9a0c433b6987f34105a0ac30b6182e5c167e1fd50ad885f942d2a09b305d985ecc3dc61fe3060985b8c172615930f699e88c3e016ed3847887a242c6176d38fa697a4cf6a64f5304698334c2da61ed30f718578c3fc60c130b718224c2fa615930bd99bd4c3faa5e030f4a831242c9216e520698786414aa1618a069c34943f0a0c4536095bd4e2f6e7d92a7a9c7d342ed24cf93dd2829248ca57b538ad887d341aca0b650bb285dbc3b3e169f054a87f54136615b305d987b8c2bc61fe305c9825cc14e615933729823c410c21e890f2a9794e3fe21e30b729c56c42d1216310b848222415a946538fa68310cfb261fd52881991b4173a179d0fce821743d8609432dc987b043e0216e30ef187b8c17c61f130b4982f4c13660c0b0fc987a542dca579304309488c498157938bff9364c1a320c450f8656e4e2d2a09b30f7185b8c12e61f01066085b52fb271eef0f1f830fcef054d938fa68310c2fda1ec10f808d8842dc60a2d0f7182e743f3a1e3f063987f541aa95e938ad887d3416021701068882c44152e0a17051887f542d2615930f7187f8c121616d305d985da4f74a16950bf6828b2c92715b105ff87ffcb2c609a10ed085dc43df615fb0ffd87c1c2d0e084704a385d1c18020bb1063899f8c3c427813348952c4e2fca1694b989c2e6c3f360b7b0eca8e902fa270cd30b698578c3fc608930be98564c1a320d250fc29b04ad2271f4d15a19c04c145a0c150ffe82a542d2a16e50fca9304c3f16084b06258578c3fc60c13044985f4c2da61d93068c933e41a4a6c138428878c29827716305418292c16c61ee332d15e04e12ba08c93dd28975c12317013848582c2c3dc60be305e985e2c3c963b550522835741a3167e38efd937a413ea1f870b728ad0c4db60b8732f19558c12160b0b0f7182f8c2f161e4b20005978e119a09ed060a87ff4152a28c304108e02c3b5a70e30bc587e2c10961ee30af187f8c2d1617d30b699d38c12d20919059487ca42cba09070583858f4180a362b0f9e5d38e119a1f490f348341c3fda1e050b6e8d8ac6fe570e38bff8d554e2c60a8306418292c2c961e4b0b1282c943cfa1ee30af182f8c17a60a930f998782c126616190fc685f643cd2167505dc82f42aac71f4d051682574119252f4acb1d848cc2c64462a4b1c7e8c3b85716386219fd0415056163848582c2c6c421ee305f18588411a60bd30ec585e2c3ba64cf93dd285da4ec0a1ec10af482a542d2a16e50fca821541a320b25052297eb288c715b1062182ffc3ffe46230ffa82034181a1e770bcf831fc3f620d43045393a8c3dae1e2121d15ee8e2bb617db04658572c10760b7b0bdd9448a874765a30f719768e2dc61df30f809d68e2da20a15043a5968e3e9a08d30ec585e2c99f27ba50bb4828b42fda0bed054a8320c2dca0b7ca751c20c49bd209f50f9f85b94aa463c990b7187b8c3e261ef30b9a87cd43cfa1790ae51d28f476aa1ee504ae823243f7a166ca251c5b8c3bc61ee305f185e2c1a961e4b3051d28f476aa095d052287ef416c608a2bb91dcc8c119615db124585d441212087504c683532e6471f4b11c054c8e3e9a0c432a888a7fc3b860ba30efe9010aea4741b50aed5548e3e9a0a9514cf83054dab9592385ff87ffc14fe4de906535448e606a310eb091c7d34136617b30f718304c2dc6090b0f698f264c2054623aae194d0af447176905609288ad4476ab904785288e2c6272238b449a08aa447085124ec5888e2b624823046985b4c3dc61fe30b7182e4c2b261f01355c8f2ccd0471e8904785208e2b621f4d3dd285da4145a08a9060a82fb4de721f01054a85b8c3bc616e50fca821543dc60be3370e82f4c3f261dd30668857a411e275c3862283462ab874ac3048582c2c3e161ee305f18304c11a60bd30bc58774c3c9608131daa8f264148a0d5d0f808955cec0a08550af48346295871f4d326185e2c1096239f0f7187f8c3dca1f150b7185b4c820564c38fa695d0c79321f0112ab87b94145a08a90ffe85da4150608d305b187b8c14963b54aba1c7d3491064a3d14ab87c54199a08c90fde92c52a6871f4d3ca185b8c947a29570f71833343dca08c90fde85e2c962979439e4c87c04142a1694a4a1c7d343c421e950b4a87b94eaba1ee3046985da42fda1ec112545990e172a1fcb0f958576c44961760a521ca22c553e1eb0a921c290c2bb61ddb0bed87f6c11960acb0ae582f2c13560b7b055d85eec2d361df10b91911f43c8a284ca021c28b414fa1682afc1d9c0cef06563d04275de0e17fe17ff0fff83364a20617870b0b87edc3d3e173f051f827bc2c7e093f0b93834fc3f120bd905719940ce3060ad726f4827d4ef397183b88191a0aa30709ab0ed585eac11961ecb05e5856ec2cf60a3b047d8e4ea8d070a4324419a20c1a5e1e4504a2951f4135617ab046582f2c197615bb047d911f42e460a3d0b6790af4ba056883b9018310a91071f4d0b718204caa221ee306098234c3e167ba50bb495c0e17da0a2cb381c5ffc96060cd9288197f742c7d4b0385ff85ffc3ffe164f0fe3878d4129d5d03affe8ad0cd5724d5d3f2e9b172ca0708010bd087d84dc0559038f8d8326c843a0a9ab881d2e74e5495103bd3e87d32c2077ba52081c5da4fc072df105165780eb0721f00b701dd80c9c0742dd04275d80e19b26203216e8310c90fa707d0ffc834bce40766d90b2191ef2c4075c03360190b743d3d5c03a16e87edad8071fff26fe9e00c2e4e08270fea9ddb2f00717ff32fe90b742e7e163f0b679c1f4c7fa4d5d056b57ff62dca1f0118ad9d814152a08d30b69858543dc61fe33aae8212c11926314b1fec20c4c1d2) (ReplayFast.packedGroup 6 0xbd30618832942c31631b9c1a85a4a863738350fff8784c1a416d1b8add8acc452d1751b8b6883344b23657eb0ac89246ab23715b104308ec02923757eb0f4485c343c6208090f498578c18a56e1b8f19824cc3dc60be30b4987e4c84357a1b98158a5a2b4370c33051987b8c2bc616930bc99086ecbd61e30be0dc7d6448123dc5068c5306e18060d390bdc8d7c41a65441b8b028f042f0371dc537f55606e11e6501b05795206e12160b0b280dc7b8c17c616930fc9997ac2c616feb9640879929fd709c10f805dfae17fa1dc2abf5c56c42da20cd11d805efae18421f00adf5c5a84753d6beba46c85b2c3b961ecb05e590fae3ef6523cbef5c56c4cbd61e310b188264411a208f0b2f5dc88c2b6145eb85829d8acd07a5183246c9af643be151eb8b7182e4cb5d61f00bf75c56c42d121e89337553baeec5608bd061e8f69acdd716a504789c374ab955aeb8ad89e3643c6272eb84c8823c2a5d75ceb3a758343c2e1e5eacae75c5ffc2b7e5ead0b1f5d3ae3ffe60eb2c758311cbed608a6ac75d23acbd5a1786a475c7ffcbed65ead0b93583ae17fe0c7f2f56834fabed70ae30f1a99dac3cfe5ead0b9f59daeb6d617172f568585ab6d75c6b36b59a5ac2b620c430ffa82034141a71ed061f5b5ae119a0a43055685ab418ba09230f16938ac9255696bb8b597ab43d3d716ba9919c9acfcd65ead0fdb5f9ae2b62302b25a0972a4bd5a0a3f0ef882fc410a208f1066885a241861726b86219cc943b864d6d0b3e91822b8d708053a35831bcc379746b8ad88310cb1da1ff50406828343f6216713cf6830faa0d7232f06a6581ae17fe17ff0fff936ac2faa1fd50bc385cfc2c7e1eef061f8213c2e4e0d3f05ec82b8cbb5655ab23a59bd2abb570c55225187c029b5736213255996aaab570a692555596ae93565f4b0fa687a54a1967cf0a4d5dace4187d71ab8ad887d341a220b11054b82e5cdd570a17051887f542d2615930f7187f8c12160bb32a9252aae85560d4f0f2799d2c109d42ab8fa68310ce8560b9d0b2e8357412ba44aab255dace43ddd44ab85ff85ffc3ffe44cb269585f543faa17870b9f858fc147e1617049f82cfc187e17270fdb87a7c1a7e0ae33e95924aca6570a9d321e9b134e5597d2b840287ebcbeda1f00a695c7c048a566325061f935b28a571f4d062185af43d7a3434a495c32f42b760bbb046587b2c3e96096b246c8fcca9c576c4d3ad65d8ae2b760bbb3315c232c3d961f4b041d825ac91b22df2b915c2ffc3ffe09fb0f1a87d1af85708010466825241a920ae8ba15d672cd61a1f4d06219bf2c10ba5d0d2415c2c64124a0918a815c5ffcf3e9602b8ed58c0acff971ecb0b6592362df971f010b718778c10261ee305f18304c3e26169305e985e2c3ba61e4b0f859de94164a40d32ae59ad2ca64555cb8fa68310c2d7a1ebd04415672e2b621f4d2a6585ec43f621e892f6582b34f9955ecb8fa69db2c2d9a7ccabb65c56c43e0216e30ef187b8c17c616930bc58352c3c961e310ff89828af99738350b498794c3c6209910b645532eb1960c1f2265c2c7cce961eeeac65dad2c706a15b10b49920caa1971f4d0f8085a543bda5510afa5ce0d413656f4b86878599c191e1e8f33a5c7f54d671474b866c9482af6970a7d0b3656d2e13d20c58b5a5c30fc3faa4f0cb9a5de6f41199534b854685d14a979434b846685874123a08bcb6a5c23343f561deb045c82ae415da0c28bca5c56c49c966a230fa682e4c3f261ee305f18234c3bc60b0b30815392e2b620861062287a242c621e310ff88564487165c4b046987b8c2dc66becbe25c2b2c17d55c4b8fa68310c2ed272a5056087c042dc609e30ef185f8cd6ba1ee30af182f8c3fc60bd30ba982fcc3ba61e4b0b79826a42bd209350f0a82fb41a321fb506ae856343b85438ba6c585da4158248830f805362e17fe17ff0fff8234c19a60ad30f718578c17c61fb30f59829cc3ee61595041a8355412ba610abb45c56c417fe17ff0fff87d54be1608d3066982b4c3dc615e305f185b8c17261fb30be987acc14e61f730f8085654106a78d9047882184188a610b04ae823242e315f0b8ad887d342ed27ba5318587c0411520ac13c6c828b42c620b0b0f448a9bac61715b105ff85ffc3ffe16e30ef187b8c17c616b3063985dcc3f260873041a85654d446610b8ad8821843d121e310ff8856442bca1e54ab05c7d342d2615930f7187f8c2dc6090b0b699840aa41715b10fa69af4c3eaa5bf3058085c041a220b1104b8835c4152e0b97051885a4c2b261d930f7187f8c1826090b0b6982ecc189617693dd2828b417da4c12adf9c56c43e9a5e7306b282d942eca0c2d0bb78767c14be0b5f0b0087b342b9a0a9504d9856cc3b660bb30bd987b8c2bc60be30ff18304c17260b5306198262c149617d3053982e2c15661593042587b4c2ed21f69267c9e3cc3fd2081905aa9aae411e21e892f295e3ce2b620bff33b9925cc10c20c19047885a24bae616310eee85c2411a21f0934b959dce2b620c4306ae828643b865d73047887a243c62159105be91822bae715b1062185a242b8a16310f52823442e1217a334b9c7e64135149738ad8834641a4a0c450b188334411e15e738ad887d3498666473062485924196e0a770fb48234c19a616d30f718578c3fc60b930be98564cd4460861062285862c8e7593324399e1ce188615c305df9658a90e715b10621946cc190a0c1f0bd8829c4c246494326d982a543dca16e50fca82154fa667d130f7185da42dc60b93048587c0411522f40a6d9d96cc2ed27ba53099596ce11a60cd30f718578ceaba17d304ae89c42a3671f4d06219658c173a0acd04a192accc2661769046987b8c2dc60b932fe987c0295677d330f7185b8c17261f013b9987a4c2b261d930af187f8c182617d305c585b4c17660c4b267c85a54152a08550b728346416fa0b250b415dcce2b6278d9047882184188a1e89068c858c42fa60ac10af18334c2ed17d338f8985a4c17a609b30b4a82a5410aa16e5206983462b267))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bbb0b5e87af419867dbaa653c56c418860c85054287a142b1e174f0fb087e84f83570a7bec088e02a14f474b06075829e3b6e0c3723a5858dabe4f160f064f91d2c171d77278fa585b2c3b9608cb0f6582f2c2b7643eaa593c77541a997327b02d856ec11961f4b04d59796c9a4d6d2785f4826629a4f23813a93c244418ce09e70bf385c5c3f2e1e972493d876c182d7127a40d85b446c41612784009ee8cff7617a1040087ffcb20e091104488324415220c6704f385f9c2e2e1e970fcb832042d020cf104e39311cc78e169d181a87c74182e1e67041d830ec147608cb056587b2c2b760a2b05358206c3ef617e10bb3821a4b73a0ae7050287de41af20983344d58f1e1486605b0add876ec177617bb046582b2c3d9615cb05b587fac1236083b05bd821ac19d60beb046d82bec12d61e7b054d9a51c3cce6cc706a6821342e460b450fae85f842b460be90fbe85df4c1496cc7852182e54868e090505028239c15ce1ed129a39fd1c2e461e8d042687bd416997f47862187c8c111a09170ec8828c42d261ee30b998292c3b860a030b62821e2a68f09290bf085d9a868f0b953e238245c3d1a52a90473876442fc21767215e9a8f4cd79694785829391c1486174d06a6821342e460b450bf09621a9c8f0a4305ca9f11cdc0e1e8d0f3282f0c154617830bf087f1412f20a110b745f11e14866f9d3623c2234b5754c4785218359cca0e570705829640c182e7c9b3fc387bd4df3a174d04269ec1aff0f1f4d052182e54122e16e5214390c1cdc0e15bb0edd82eec3cca08cb056587b2c1236083b043582fac133608db049d825ac3cf61de50f4682f0c2d460aa3295485f842f0608e70fe29521c3b221f850adc82eb43dda6e1b0fec828b42e920c150f1c931b41529428786a68a8fc172a1dbb0565820ac2ec154878466858a43b5a0b1d05745621e119a1e650fe29fc1c3d06177d17d187de2fe0f08cd0ad185e0c16ba1e030ed655c1e3cce0cd923a5901eaf60f088d0b9182dec11960cbb0add8775488f94307852182e54e0b60cbd046585a8c3eb61e8cb283c5a74182e474b0f335641e3ffe62070f638771c2c4e0927045385a9c2b4e7206b703c290c172a09a504d1988f43d1a08cb046d9c16c15961dbab903c7ffcc3b60b26b103d17aca77615b10466877c417e27cbb06a6834341a120a8d064685824c8f67b7b181a98aecfd762d31382d832f4117a1ecb046585b742c7a1fdd0bf5832ec3b5a60bd047687d8490f64afb28fd83444162217110b338259c3ece0a310fa487e143d2668d90f1c547ee3e9a6afb05248592414ee0877061b824dc166e1637066c87644b4361798b57ddc3ecc6f54afb8ad88310c190a0a850b4287a142bde0c0f0ac7830bc2e9e24090fa48764418661e390f71834cae1f715b1062182034181a16df0b9787cfcbb4616e50ec887b8c3de61f34bdbdc20ec79b208cb061e832ec2b76447cb1bdc2334c5763cd93f5d8b4c4e0b60cbd045e87b2c119616dd0b1e87f742fd60cbb0ed6982f411da1f61243d999ec3d1e0c8f30ed8243accf77a7b335e82b3af4f76a7b343d9876ad4f71f4d0621821743c9e0abf0ee7832bc19b21d91383d9686c1a521798b23dc779c2c1e0c9f39dd82e3ad0f7474b06a7521ee120a09b8b83dc7e14ea3678bb0f80501eeac16768abfddc26ac3b5617ab046587b2c179615bb051d823eca2455bbbb0ed8793c191e73bb866c96fcaa77743bb1c058c0d2877755ad302d5f6eecc767eeb064185e2c18961ee3060985b8c17261d9328f585abc2c0a1ff90f4794e941add7ebb8521856ec2f7608cb0ae582dec2fb61723054683532b577084d0b915aaee10020be10b3087984470962bb861e956b411797cbb8426992eca17638930465856ec547d64bbb41e9460c470178bb8b71973743dc61693355c5c2ee119615baa85dcc0d417060a3b3dc485d32be770cd932495bcee17fe17ff0fff87dfc17b20aa6a39dc2ffc3ffe09fb05ec87d1a967708cb0fa592362a6770bff0af3998ec1a3d7d3b8b498564c3b261ee30ff18304c12160a4b05d98312cbe360a950b4182a0c3dca0d530f699076abc7708d327ae833642ed1763bb2f596f448eb5663b8fa68310ce87616bd0f5e82b0cfdd60c830bc58312c3dc60c130b718764c4565743bb21d85fbcc3b5643b8ad88310c3ffe5e5b30ed87fd4101a0c0d050687ec42ce21f43045395f6cab3577dbbb1598b6aafb763db2aad85c3cf73617e935edcd884706a5b9b0bf08273ac7b71f4d3ad182854bb460bf30f718578c2d2609b30bc58342c79660a950b5287b948f4a0a82b0eddbb6cbab541db8fa68310c98b60a2cb76dc7d34142a16d113999206cb0361ee50b72828b4126a1ffd296dca30c14e962dbbacd9f96a85b715b10fa687ffce4b6475b1e5985a4c2b2642bd0f7187f8c14260b130ef982ecc152a1ee50b72828b4126a08a93ad182704191215e0a3adc7d34194a65eb05c987b8c11a609b30bb482a5411527cf0aeadc7c04dab716e3251e9cb7452ad555bbacd823341486762b2495822f4fcb6606b0bae87d74dcb67a1abf2ddaface1355e5b8bd082002dcb748d90b658772c3d960bcb0fbd878ecd3c15a5b8aed998ac17b54a5b8b52858c2e4b71fd5319287f54dde248dd05d991194f1b14c5b8efe82fb43b86176905b4831f4f1d9585b85ca826ace625485b85258770ae0b7083b05bd8c43ac0b708cd0521832f4117a1f5d0bae830f43fba172320ae876b2f737474b052756e6e122608d3063987d343ffe6f39046c828b43ed20a6d0fd699292eb37380b14965566e187e1fd5319287c043e9a0815301e9dcb4bbba09b305d985c3c3dc61fe33b15825cc1216159318988335415aa1ee50460828b42c6215ed25c050a6e8fb20c10be4dc242c16161f0b0f7182f8c182616930fc98204cb13765eb11595a26e2e9a44e905a65c26e70164eeaa84dc583cb7d61f56a04dc281cb7d61dfaaf8ddfd0418856f1b8b8796fac3dad771b84008298412121f812ad883532b6371f590bcc5ac6e2d26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4de92cb485ec414e21eef0ac7830bc10423331267c87d2c11a608cb0f718576c17262048bd87c27e49bd15b0f8fa68310c901e720f05fc9a7dcb41e7a97234b9e83c2f3a1f9d04e1878fc3c9e4de90fea8336413ea0abf0b7285f944db609b30bd987b8c182616e30f698f264b7261768bd07d87dce5ed5a0f85ab8775c3dae6f76b907c56c412e20d71040b82a5c174e4697050b87f5417f24de904fa8785c2dca17e51a455203e2b621f4d0418877e4d3ee1e21351b99fdc1a220b11054b9baaacfef0c4332fb87b0c13861e3f25fbc7f54e7ef17e521fb85a52c7ef0c7306aa50fde13660bb30f7187f8c2dc60b930ac995c5acbef72f73d4b9429c2b1d59f78fa4824e2d3ef0aef040b85b7c2bbe6f76b0fbc2d5cf52e158f066c91a5c3dde0aef2d7b9a9a4a20608212cb456bde13ea15ef30918db6ae5ef6f773a7b87b5c9bd209750b6f9ea5c99ef5a3705275d3de91ee1f750b6f593de2bb617db04658572c2f766a96a47bdea5c81ed70f78fea97772a1ef1f4b385d994da81ef0a4f066c9e1cc2dbd6f77a65b856ec3b760bbb0bdd8232c15961ecb0ae587d2c13561eeb0ff58316c19b6083b069d821ac17d6099b0f2d824ec14360d5b0bed966dc106255ad3f3b89bc42e997e7784ba9ea5c3f4208010ef889bc458961e090530830241a9a1f8105e085f043bc25c770f1097e0ab8ef1f8f05678336488ed74778bc58792c3e165322a23bc233414860b95069a906f4189a15a505318318c2e3a1dad05d6936dc3dea0d830502824143bca17af0497820a4198a1ed10fa487e143dda5a670b2e91d329b6f08cd05fa9505c2dfa7b170b76876d2b36f7eb73d4b8b30412ea46371b159f8943be17eb784108ccc419ae23813d5b5dade1486174d05a68213478817ab7856b87f54d96e174d0ef8832342dae17e506ba85b9465996cb784ba9d8f2996f55370418937a412ea09f53b9b8ccc43e960ccb3b93994dc11960acb0aed832ec15b6232f1d245dcde2b627a97258b90a5c17e25d37066f82b7cc66e5801047858cde3b1a3b6d1fc18af0aba6f5a3727015b4de2bb608cb0fa590492aa6f61d7389b594de2d961dcb0f6582f2c3ef61e3b244b5c4deac6e7a97214b8795c19ae76d7066c85b5c19ea5962ab1bc25d4f52e46378f2b8335cb46f0cd92cb15a8dea3ae5836a51bc290c172a174d0b5187a34678208cb0fad5b0de2b6216e30ef187b8c17c616930fc998472b06f1f553b939d69a906f6d5b381bc7d3487ae65eb2df685a4c2b261d930f7187f8c18260a4b0b698312cbe36176938b18d5542d060bed2c7350f5e3e9a0b93042987b8c182608d30bc58252c2ed271631daa97c6c17da2b4d0b415475e3eaa6126b0ebdea5c962e4ed72f6bdefacddaf08f536ad53b5e11ea72d6bb6bc32342e9a0a6106048576cc49208cb062d834d2e5af5f830fc798b5e19b2560b3ca55f35e17fe17ff0fff82dfc2efe1f7f047f8291c2c8e0897064b835dc3fde085f0adf82a9cfcae1fa505c4826242bae1df104d5876ac2f566c97046587b2c1796164f0b35856ec2d960a3b047d85fe4197a08bd188791f642b9e1f5920ab8223cc2ae09dea8abc3084bab561578b7a9ac5a82af48d927d35f95e2ffe429705f89695cccae17f90aeb5995e2ffe5beb05fc8223ab4af17ff2b4b8575cb7d6088f22cb9ea5c2c9e09df0bff9815c2b76362b13788232c3c0a1f4b04578b12cb6b209753d0b5815e2ffe4b1731cb8f2642dc61de30f7182f8c1116178b0f2594e5ce72e4b97b06c822bae72f1e05109d54e5e12ea5ca2b1cbd365c3c8a1e05109d825d4ca054d978bff822bcdd4a0975306c5165e164233312b4287d2c199616cb3b938232c15961ecb0add828ac3ef6429b045e55a5ee52e5a9732f051a5eab5a4b16bd4bc5984ac2d5a978fba9876ad52f083b05bd9225ae52f65e11b9985bd4dab5429784009025c110247e6b64bc26ac3b5617ab046587b2c179615bb051d823ec912f0cbd2fd3822f2a12f0905047e8210a812f44170ef8826ac119615bb258b9b45aae2f1f0132f58b2ca8e2f1f75246e5ec5e3d72711704dc5ac5e3c4276d2a58bddc9c701623812a628c43a862f0af92e8b5f45e11f6310eae8bc5694cc796d178ef8856ac3b5617ab056587b2c17960a2b051d823ec853571178ffc830e2a22f08cd0521982f41946176d0b5d87bf43d960c7aab0bc79848fcd66178fa487e1416717a178bff8ffbc2bad6a17b90b859748471721785e988d5c2fa56217b00b82002842f0acb0f6582f2c14561f7b0f1d90a6aa82f1f05041c833e2882f08bd0add8232c135658450ef85c05e3b221e7d2c335805e3f0216cb0ee59dc9c3d960bcb268a87dec3c7647d8a3f3c2e543be209ab0ed585eac11961ecb05e587f2c2b760a3b047d832f4117a5fa70bb05979ecbd668dca2f3c592c3c9615e305f182fcc15e60935063a5879e2cd616e8a0f3c290c172a0add0b51941aa9dcf167b0f3d825ec11961ecb0ae5820ec17760d6b3973d3e9c197952e7b673830c42d4a65eb386e8220ad9cf16930ec987b8c18260a4b062597c6c110558e78fa68310c12160a4b051687ef43b8540e78ad88264476015f678fa68310c11e61df304858292c3b860a2d049a856343c2a1fb4b9b3c7d346ea60c42b1b3c56c42dc60b930ef987c0411e209150ec6859d2cacf178b0fc587b8c2bc65a670be98257448ed51678ad88310c190a0a850b42857bc185e09af220d876443da24c1abd33dbf3410015a678fa685ccc12160a2d0b0182aa410f142678ad8826842b421da10f038341c160e09070fc29e19e198a7c1aac33d4374c0ce1e31061882b44863560678b52997ace1ba1682afd3c2334f3c20a42a7d3c23342dd21ee921a5823b43b597ba7b6ad92e9ab74f174d06468cf02974f580132f596fb42d261d930f718304c14960c4b20005d69ee64e75272ad6832f4117a165d0b6e858f4e14e5f2726539829cf54e1f8f04878205c2fbe16df0aef8336480f57aa7a5538599c8e960966a553d4a9cf736170ea953c7d341886) (ReplayFast.packedGroup 6 0x427f8fa69dafc18920a490b2487e9c196e0a770bbb827dc14021dcd05b48234c2da61ed30f7187f8c18260b1305c9830cc13161593042585ecccbd61f750ad882ffc3ffe1e310b1891d7cd5721ed10478827843e6e0bf104c882cdcc14e35550b2287fe43bba5ebf0f328af043e355ebf84628771418b20936bb5fc7d34f63e5d3f06b282d943bce176f0ecf8297c16be175f0b0087b342b9a1f75054a826cc2b660bb30bd987b8c2bc61fe3060982e4c16a60a4b04a98564c10961ed332f5878c42c625f270bf497c6ce2c616833e9f82da43ed21db9046c826a2fa7f16390f64574fe3e9a0c43209f82af42d7a1ebd066182b0c2d860b9704ff87dd4fb7651d73197504fe3e9a0c432c6f87b0c13860a970f7f82b34139a09430ba187dd487ee475f0f1f96eec2fd26fdf050a98c6cd5721f010ad885b8c3bc66c370f7182f8c3b16178b0fc99be7ccbd608f12ad282df2dfbf15b10bff82a542dca7cdf355c95b7c3e0216e304f18778c2fc61ee30af182f8c3fc61e53046985d4c17e61e0b0fc985bcc3f1a65eb0478824d43f6a1e3104c88300cbc761ec904d4823643ed156df8b688f2ccf33e0a31065287a24c0ce1ee30f898234c8b3e0850be6fc5a4c2b261ee30ff185b8c2da61f013b0285f843b9d58df8ad894d7c1a220b1104b8835c43eea0a310b498764c3dc60c1305258312cf6bd475f8fea92c4af6bf35553e9d97c6c182a58e70b4154d7e2b620c43224f87dc42f620a7105a18230c3eea579f34af5157e19b26122bcafc7b44180617b8b4afc5ffc3e0216e304f18778c10261ee30af182f8c182609130b49826cc18e60c0b0bc58782c3f2608730f8590c7c2b2a1f8d322f85b943dca2873060a88d02c8bf1f4d0bff87ffc152a5523060a831845e826f9f0bd6829f43e1a0b54b7cfc320c2d0617b5252d55e7e2da20a15234f85b943dca619f3ccf87b8c3e261693046985e2c79660a310b528329410a2168322cfc58e43ed1799f8bff823cc3be6160b049a87e3410e9619f8fea991b4b072234104d987ff43dc608f30ef9996928d3f1f4d12ab88e7c533e09b305d987b8c3fc615931e5985a94194a16830bb487da418da4c4ea24fc56c418865a970ffa82034181a0a0d0f3f87ec42ce21f430fba9ee6c2fd270f7061f98f6cd7b57b1f85ff857fc2b2e091f04af831fc15fe791ea18fc7f54c6497d1f84d585eac11960bcb0aed823ec2e9a6c4705a65e47ed7de1f752c0f859a4f5de1ee30b498794c13660c7324a187f548c3e1ec13b1d8f2ca8c3f15b10fa687c043bc6081305f18304c3f2608730f85997ac2b2a16310f188334481ce6223277788202b03f601f056087b049036581b216d5807e17fe1f010b7187b8c2d2608d30fb482364179e6ab9238b85f841a7d6befb67787dd4f5de1ee30b498794c11a60c730ad887d342ed20cd90652878c479661f010ef182f8c3f260873355c91c5c11e240e70aca93bbe3fe217f10f6487b943f5a0b54bd77c5b8c172665eb05ff90fdc456667c1215e834fc2fc20bceb677c7dd416d208d30b6987b8c3fc616e305c98564cb13548ef8fa687ffc8cde7eaf0624829242ff608070fd38319c3b8e1f890edb82fe4e6de09750fba9c5bae6df496f21b7985bc18ad436fbd4b91a5c13ea16370bdb821dc19b21fd50bf285b9412d2312f044a525bea2de716fa6478315aa2df083130b7c7884d46e17b70fea82da43da60c130bf285ecc2d29466f8fa687ffc1aca0b650bb282a1c3d0e1de70bf385dbc3b3e0a5f049387e24193e0bf93437906bc2dea7baeb437c25d4f75e1f57234b827d42d3e099f136d826cc17661ee30ff18292c10964000bdd7c56c410621e21351b82a542d3e09b30ad982ecc3faa1ee30af187f8c1726097305398564ccbd66e530f18823c42fe21ff10f2a506be9bd21f56bf57c56c43ffe54af0f0087a8416e21efb0afd8791c118e1f8906c3972bc17f27caf0fba932baf95f4de90efd572be12ea0bf92657dea5ce95f5f3b0f03552be18861fff3e978330c158616c3056382e5c3f2e1e430ad387e242fbe7b2f04ba82fe48d2e0b3f14ab99742f65f432f0418877e43c421f75351b98cbe97ee0b3ea197d323c3fad7d2f8fff95b3c3d8e09c70b138229c2d4e09fb05fc87ffcf05e1fc7364b993dcfc5e412f86c4877c2fc5f522f04ba87ffc164e5a2f0f9385b9456867a2fb6ad89a7ab45f1fff04fa8571c3c4261daa917db0bc2e99622f847a87ffc164e1e2139035b0be979e38710fff87c9caf3a0b26a217c892c3be1782f8bf483364d79d682f840082334172a1f6d062082f92805f51573dd35ff3e2dc61de3040987b8c17c60c133a3b59f3e14860a8d06848d144d3796bcfb1e792f3e3ffe73cf8bba82c9aa79f16f5059358f3ea39e1fff05939924cef060d890ef8826ac3b5617ab046587b2c179615bb051d9f45aa39f1fff3f679924c164d7ecf8fff85e242b8e1e2105935db3e3c0a09b0ab67c20043f125e5b234782444192209e70b8b87a5ca71e1df935c797b5c3e9a08f527279ed3ca29e674f0b4987a4c3b261ee30af18304c12160a4b04a98312cbe3671630b41831b483b5674f8b1891d3edab66becbda7dee9ca29e1f6905b4833641ace64f705a682634ca9e1ee30b49858c415825d5ab2a7c5b8c11e61df30f80824d415821ec1043a5453e11a616d30f7187f8c2dc615932df65393e3e9a16a50652997acc0ce0b930fc987b8c17c608d30bc582c2c3ed217690541831b4ae054c4f8fa685b8c12167e02b227c7d34188616930ec987b8c1826090b05258312cbe36732538b185a0c3b861dfd179e55e3e11ea1ed13893920dca1ba45ecb5c7c25d4971f49270f108305aa71f17a73f47825d413ea5e8f048b8305c2c2e0bf90b728ad0c4aae397f047387814c31e5a3706b35863ec0b60a1119115fa3ef61e53a8af47c25d4182e0bf9216e5da3e1486174d1c9882d328d1f5b0f04ba9ca3c3bf21f7534fb5ca3e2b625c8f04b882e9cf91f0bf926f45723e991e0bf92d075323e2b627a97234b9a9a417f2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1c0e6d0c7984862e08010ef8876ac3d9616cb2b02877045bbd85a184009a9a413ea1e610ef8876ac3d9616cb2b0287704653db1a18faaae604ea4655ad05fcbca838343f6a175208791414a21f4b0f328232c14c2248b053c9b52bed43080105ca877c4135617ab046582f2c3f961deb0fad823ec7e2695210bb0834c42c828d40f950c20043e9a0c4305ca9529412ea09f57f109745c3be209ab0ad585eac11960acb05e587f2c3bd61f5b0595823ecd5763f130fd087d8417c217e10bb085d441a621fd10b20a54843e468d417b9082f342f9a0b9d0f2382a5c157e0caf441085b943cfa162511cf85a0bee431f4d5010b1485d642d0210524829dc126e1637059b821dc11b2d540f590c7d341aca0b650fb28767c133e08cf0b1782e3c938208d90f3e85cd41a1a0d4d04c68775410ea1f3d0ef9859743dc60bd3211c6548614860b950f46b75038a4315b10621832142d0a17070b73832dc2ede15ef06178563c8abe16e50f3e8955cb3ee1f0123c8834cbfc4315b106218290c17fe0bf1355d824241a9a084d75e0ba9043e9616cb046587b2c16760cfb1245912f43b561f7b069882314134a17230fd0829843ec217e116e287754a6960a790f9e85674da96165d04f6b0085404290214410b4084190a1e85046185d3c185e158f3e0d8236484721ddd05e987b8c13158821b0868793c3e920caee810e3f054f8190218fa683124e019a021b22885abb80431f4d05b287d94119e162f05c79dc8c11b22bc5211c63f062b621e7106b8821c43ece5f110f0b69f07a9024cf736ad8ad0cf2869d812bce8313bd7830c050f028ee3b97830bff0aff85d1c2b2e0af7048f8257c18fe0aff5ee060f062bea17055e606f70617fe0bf90bba9c7fc568667c13ca1834fd3b026abb04a76570617fe09110afd8319c13ce17e70b8b87a5c3b2e7e8f04ba827d4182e091758e0c5b9417f24400c8e0da9a5c3830bf92cb4687063ffe0c5704eb85d5c11ae1f570feb82d5c174e1dd70f6b82fec2f4e15c70efda1b052581a6c18fa6bb604188586c185fc85dd4dab62b433ca199f053b020ad7355d8795be5831fff0bc487e242b8d92c1866b87ffc164e0bff3126a730417bdbcc1afd48e76c59819cc18571876dde9820aef0fef9f23be9830975113785b7c15be0d8705778205c2bbe17df064f87f7c17f269f736ad828441002a5410ef89745c135615ab0ed585eac6c5608cb056587b2c17961deb0f8d8576c19760b2b056d85b2c11f6bb411fca88cbcac0a1dc12fa06ed0610020a4305f08fc4c2fc26abb0fe887e041a620acf0fc78590411b21f010694bb50446e2dd418b91821341a99ed418f91b5504125e8d4184a2bd5063cca0a79045c755063cfa1f493824825a34a83080105219b4dcf412362b752087d2c199616cb046582b2c3d961f1b065d8922c16560adb0ed587dec1a621dc10fd098bfc3cc20a610f0487f44ee36084d0fc78799414f21dd50b9183364da961f3d0f919a85c125dea41c8208232c1356732316258a61b64830bff0bff87ffc16fe1f7f047f833fc148e1647044b8325c1aee1fef040f8217c18be15bf0edf82a9c2bae0b8950208219472020b7b0fbd823ec11961ecb05e585b2c2f5633310ef8a41065896248af020c3144d851a0418bffade042faa163504ef858fd3f030bf977c0c5dd4fe39af81852182f1414f252a90b916de0617f28b810410aee0417e2fb8139cbbe603f70317ff75c06ee062ffe5d1739d4bae0612ea09df36ad8f263170317ff69c08277b67035d1735d474e062ffe177536ad8ad0c8ebe163f3ca1a7604d576164ecec0c3364ab85ed8184d982ecc3dc61fe304858292c10965f1b38b185a0c53fe0a7d36b67e6062ffe4b96dcc0d06d43e35d9818bff820c43bf286817f4082dfc11fe0a47044b835dc3fde085f0adfb5a0413bdfe818fff87e243d8e1dc70b138249c114e16a70ad387becc45dd6818f1096a5b2d0317ff0fff827ec3f121646c340d796c2b620bff0bff87ffd71021e0104808340416e217710f7d857ec3ff61f070b438211c148e1e470ba38231c198e0bd90571878d529021e2106c375206e95e0d86ca40c361c2dea74af15a191d7cd5760b86dc40c2ffc2ffe1fff698082dfc2efe1f7f047f833fc112e0c9706bb82ddc3fde081f042f8317c2b7e1dbf05539bcecbdae08f50bff9c49caf1e6ed70b379ae94e06e1ff9066c823642c9e15cf0b229e06c720208fb05e585eac52d1d301d68085fd4162e167705f782e7c3f7e097f7680878843dbded01ad4b87b7b5a03850104b282f9c136e1f6f0bcf8797c3ebe5ed72d4b82a7b0a03b101044287b9c156e08ef0bf78587c3e3e5ed72d4b85bbb6203960104248219c2d6e15b70f3b823dc2bee5ed75b0077806172a1f5b0aed87a342e99ce018f719216b1c030cbd3b47822f36c0308f530ed82edb2c03ea0104888319c13ce17e70b8b87a5c3f2e08f525c77a8063ffea2010f638771c2c4e0927045385a9c2b4e622ed100c2ffdc80217d5312694f74bfba1e350f108565c15ee091f04afa500368030905047e87e0b28031f7539fb7900617fe63ff1c8082b8c3ec60b7b0fbd823ec2bfe1597057b8247c12be0c7f057f8232c3d960bcb0aed85b2c2f5647ff04ba82ffc17be1e21283e93f528fff238125ff8b04470e21e4ca5ffc2ffc2d7e0af5201758ffee2fe1db7047a907fc102e65fea6ffc7b1419a216e10544597fe2dbe0c9f3df582bbc2bbe17df36ad5c7fe17fe15ff057f9b56a83ff0817064f85f7cb9fe0aef0b6f8577cbab566ff846582b2c3d9615db065d856ec15b61dab317fc77c43cc209092835573fe2dbe0aef0aef93dfc11520ac12727858c42d261d930f718304c14960c4b2f8d9c58c2d060bfd2c7353dfec5ae4e4f23bf9913c5965477fb89385b44906e1631055285a4c3d2615930ec987b8c2bc61fe306098292c12a616d306258ed5416d216830fde87b22e2ff0bff0f10909fc3db20ad905ec857fc2b2e0af7048f8257c18fe0aff04a782f3c3eea42bd35ae9caf4ae2d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7d1865e822f4172a29690bb0ba64483cddbd184d387e24c49a8c90d5e8d89348bd5cbd18ec68334410e9f3d185ff87ffd87a20aff04d387e2513a1c3d18fffafb44138e0bc70f138349c194e16a70ed3b97458ba21fa54f6897f75ada1e5d18fffb66042f8dc5d18eeca2744825e61db0fff820846e6669812d6e8289b13a3d6d1728897f7363a3d9812dee7474617fe17ff0fff85bfc2efebed10f537fb462ffe8350df68c7e243c6ad6d0cf68c7ffc100a8d11051373b462ffe1fff05bf878d42d4dd6d18fa68310c17fe17ff0fffb03443b3a0b9d0bce87e741a8e1e97047b8587c3cbe1fbf057f87bfc16fe16a705ec82b8d41a216f57648878fc3faa4bf71b9985b8c13c61fa10fb087b8c2bc60c7306b9825542e2a16d4dc68c232c2daa909104b9835343dc60d0d31fb7c34691b21721066585b2c842e1dcad068f6604191dc0d185ff85ffd4aa2086505328e40416f61f7b047d8232c3d960bcb0b3585b2c147617ab6da8b2d4418be0ae306af76d4617fe17ff0eff82b8c19fdcb518bff87ffdbaa20ae30b238325c16ee0aa77ea8a0d47b302088efea8d2364a96a3f32eea8c2ffc3ffe15ff0fa38765c2dee0d1f053f8269c470216f541886954617fe17ff0fffbc5443bfe0d5f0b7f87dfc134ee6110aeca3243e2a3e1516cc087a3c3eeaf990f0a8c29a43bb20d030b7aaa944100aae510fafa6944175dae518fa68310c2ffef991055e85af43d7a1f970afb825fc13fe08ff3edd828848a559a51ad6e8dcccc3b5aa51852185ffdd8a215f104c283614190e15e70f5b833bc103e1e1f044f94cec10426b40f628c7ffd18a215a77cc86314768a21f5f7cc86d14760a20a9d7828b11442beef990e228fbe454b2217ff642885dfc43e26d6b259d856eb90a3643d4428db134a559f0518563be64360a35e5b0bffb7e443e2e09770edf821fc1afe5a5b372677e474b22af9177c8c7e5df321af918400823342ffed39105bb833dc2bee1e8104569f0ac2cd6096b046587b2c2b360bdb05dd822f4162ae51150c887edba72308cd05219f35d8b22492b062ebb244ec565a5b331d822f410424b4175488232d21220d4d604883234852da591855ebe6438b231dab3fe58d2cbf32361db36ad8dccbb32331114cc8c2e343b85e991848492c9b53230b950ef8826ac11961fcb0b3587ba42d321760d0c8c7754b0b5c191841d830eccdfe0a3adf48cdccc144216e304f18778c10261ee30af182f8c18261f130b49826cc18e6178b06b987e4c3c961f0b29757aa46119a0a430b35832ec3dd24fa70476830ec14760acb0f6582b6c3ef641e70fae82a647099ec91bacdab246ee4e55ad38536324617fe1fff0aff85d1c3e8e15970ecb82bdc2dee091f068f8257c18fe0a7f057f8269dec225beb698885f5ba1230d090f32642463e960cdb11c0abc4381239f110fa58232c2bb6f31106a667c47da2234c106a66bc4614867a670ef883134f89a1e090f319ac742dd1a7118400859ac3e361ee90b7482f042c821df1268a878242cb21e64f988cb10446e1b31185ffbb843a6230bff05ef85fe42deadd10e188c2ffdfa218311f288834fbfa2308054688825bbba2361db38ff8dccbda230bdb0f65825ac7e658d118b7a91b73ea23083126f46d446131ed511ecc0bcb854381e5118bfc9f3734a231fff0aed82f6c2fb608cb0f658572c3e96083b04b585eec525a0cbd27d382084a67a15c7059385fe42dea643adf08c7ffc2f8ed9814b087b846104261db05ef7384743821656c708c7f55df01f61185ff85a3dcc229611d3b0a8703cc230bff6cc085a3b8c23174d05a683434131af5e141f087a7c3faa0bf90ef8826ac2b5617ab046582b2c17961f2b0f8d87d6c16760cbb0add859ec145616eb056d823ed1c02159d06218290c2fca0c4d11978a7b43b4678a505318318c451208210f3287cf43f060b350bc2859743e3217bd055a85ac43ec20c110ba88566416b21e2955f087b8c11a60d4b0bb482a9411461dc30b258792c2bc60be30b098778c9fd5abe18fa682ffc12e608f30ef98262c13aa093505ee857b43ce983e18ef8826adb8c208cb251b856eca1d1ade186218292c2e964962faf0c2be4180a1e050b8282ebc3c5e480919e08300c2eea525d04659af44c67a3c99059d856ec2fca40a50ace87a7c199e163d045e6078614220a9f737082be4f8121ddb05658796c5c8a1e610acf85e3c19ea5a36f370cd2b4408a0cab7c3087b2c19360bdb33e785d33d5c315b105c98294c8be98ae18b2887ad3e5c308cd052182ffc3ffea761055e856f4177a16230f118331c2d8e1797042b827dc2e3e175f0f3f87bfc2f861dff0ed3a4b0415c688e15470ba384d8122870f470c2fe56701a8e1a1048af05bc0188e184ba827d42bea09bf0b7282fe54d8226db12ab9b56cf286173f1cbfa76043d5e0b4f0f02859147e7e0a51055c906d43bd5a761af2d82ffc3ffefd6104328e40415c60b7b047d8765c1a3e0a7f04d38232c1796593d1f9585eac49161df0feb0c2ffc3ffec9617b30822143e0e1ee70af382adc11de17ef0b0f8347c3c4ed9613534937a413f20a2eecb0c25d413ea16ef58e0877bb92c31fff0bfa8211c162e1f170b3b82fbc173e1fbf06539b9359cc2097504fa87b7d638208bee730d648c15f25fa8fb30c7ffd20c21ec704e38771c2c4e0927045385a9c2b4e1efb4960ad18413eaec614e30b71843be21651064685d342bb608cb062d834d412c26248ee30df47c14859c618bbaa2183d8c31fff0b9387f553f018c6185ca9536416c1b4618fff87c9c2dca0d7505fca9b04f45d8461bfe79780bf0c31f2b06558232c3d9609ab05bd82f6ced6d88618fff87f1d60c30cd905fc9658b20c395c14960828450782cbc12477ac6853b4291c104ba827d52f41cfa1e9d08fe543be209ab41d0856ab2f438ba105fc9745c67821df11b158232c2b560cbb056582b6c465e3f94c5d0df895a741f3a1ea40933dcba6dd3a19b15ba9047f2a1f4b0665a0e8611960acb065d82b6c465d9da1c2d0b368413ea) (ReplayFast.packedGroup 6 0xf5498ad88290df8920b01048882c443e220d71043387b9c162e0a9705cb876c504920a692df5917ac174e16f50bfcbb244142e71ab0fea820852492302b2d2db28c412ce1fa10ef8824243c120d4d35a0826343cc6a631059a9a6f42fca08750f918ea8c3be673670f71825743dca502ac924c201419ce17e5060194b6b0493d5110b337f126100208cd76848212412920d4905a487fec14ce1eb70f3b825dc11ee15f70f4082cb4115a177558247612614861f5d0f4c8d1442e45c849852182f0c187a447cd824ed224146ed981052bb4e2410420d0305fca7e24ac7a1fb6cfc4eae2414866d5b15a19e50d3b021e3714b4826ac2f5608cb05e582cec11f6159d065e822f43eba723cd5c4c56ec119609ab36ad8ad0d1b11d389eac4856ec2f7608cb0ae5826ac2fb62cc104fa831dc17f2a6c11fffa3626f2869d8114b4878dbab130d0305fcb5a242b3a0cbd045e9700c14860c3d0b1e834dc11b2a1890aed8232c16f617230fae9658c3c6da18985219b56c568679434ec0878dc3eba172305bd8232dd3227bc0fb44d6b747932733ceb44c2e541676173b0f9d822ec11960acb0f658572c1356159b05cd87e6c16f60beb05ed82aac3b2a1fa11660827d418ee0b150b72a9b044aae26db1cbf87edc2e6e1e0557846d226172a9d09068285a8419d2166b0f35825ac1ad608cb056587b2c2b9609ab0acd82e6c3f360cdb05bd82fac15760bdb05dd82aac3b2a1fa1058a98bfd5e130a431d2085f84109a098d0eea877c41a6e17230f9e878243cc20c090f91859743c6e0cb1045c87d642ea217370afc87e1452aea309b90b85c6415921f0139b38285475459d09da788295bda1315b17e0482404134215a105d085dc42bf61f0704238791d04120a6922f59026c2dea17f9530485814100a0b0760d89ea5c8d2e0b87570485eec2b9617db0bf28dacc131a26f106a66b826197a08bd0b2e85b7484ce4297053087784c42da609bbed9d8acb4b60b870feab082460564b41790482a74d89a46acf904c32f4117a165d0b6ebaa442fcab8d0e104c2084e7e18209ea888281bf813d4f16a8887a3c191e0c370b8787c3c141e1e677c04825d548121f75670869026d4d2f5110afc87fdbf013f4f10418bc02415f215a5331ebd44411627e24f804edbc48d2eb981050887d34119a362b75789d48c701609f5058785b959de208cb0fad832ec19f63f13355d82f842ea23f2b05fbaf7c5d3220a6104848782488fa1f3d16e2912742cbac1a10ed687fdc13da15f957e8abbc41459bdf18fa6823343be295210ad587c8c15960b2b0fe8b06843fee15f90f3eabf44568629570f8082854152a1f4170f89cd2c3e7a1dad0b6e82eb456ce0a2cf0f8c23342cba21d90f36826343b5a3aa304f69cd9d5de30ac9297a73bc63e9609ab7520877c36de3aaf11b15babc413eadaf115e1832f443b208cb1d4a76bc79f4285a166d07abc7cdc273a8d578cccc43e960ccb0b658232c15961ecb0f8d8576c197615bb056d876ac74921df17678c290c465e0c4d06a28d143e9e3ce115a78c5fe5e2a1d4f18fa6829a52f620c490524859243c920c67055b829dc2cee1ef72df58315c2dea17f9764885edd56e2292d054e990f414761e3b0f6582f2c3b561dcb3d3387e843ec2093775b885814100a0b370f9b83315b6e229690b1b76dc63eb21f851dbb7adc6d89a5e2cd5b8c233414867a970b1ba45c4ec565a5b2495822f558e2165d0b6ebaac491b21f4b066585b2c3b9608cb056587b2c17961f1b065d826ec3ef61e3b20f391f642c5a09370f1e87d642cc61e650bc287d84ee9a1e18c8b8c5814100a0b370f9b87e154ce248d90fa585b2c3b9608cb0f6582f2c2b761f7b0f1d832f544e208bcd338eb1c43f421f610aed85f6c119615cb0fa5826ac2f767a67065e822f4126e165d0b6e9e19b44e3165d0b6e91f64126e1f590662878647b8a0b98d638c7e843ec290710b0282014166e1f370fc285f9418061ed10fdc85ccc3e660cb30f718578c18266b1b06798202c3b2265a4c838dd8ac9256c59125a0822f42cba16dd241582f4c3dc60c3375488232c3e967a672d8d824db2f6317756dd8a4ec42bce17ef2414beac42eaddbb18bfa87c5c3f7e6e4d2d2d8340c15f20d0557288275b276315b10621b46c4101a0a0d0b8b82efc2cfe6f1b22f596fac2ff2ec91061f87f5563627a975cd8981adb3620d410b6e9105b736308215f48766c6c64a606b040a8335412e61ee304d99dcb36363c1911496746c7256245eb2df5bfac58363292d3acdb0643fd63d6b1057c820157da21fd70eeb8355d59220ad70fea90273ad63762b2d2d98b6c9256c5915d58822f3f56317f96b686eac7ac62f0d125a0a54c3d5630cdb056d8232c15961f1b75488332c91b192b184008224419221e97725885e9c1a0a16a11911832c43e560aab04658572c10760d6b14969cb9bc96308310bfcb03438963f8b168e88777bf16317ff2f2daa2c4192ef3d1060b6a2c62ffeb0b179e882dfdf321b0b1b2f082ffd2e6208651c8082b8c16f61f7b0b7b8357c15fe08cb0f65acc442cd616cb051d94d347e65973185ff87ffd0e620d5f6de861cc63ffe0a9f0b7787b7d5662624d05936acc63ffe0bb70aef82c9d57a21f8976488337d14625a5b3b15b28c5ac620b3523a7a14c49682302b5a9882a7510a1b531a495822f52a63ea910465a424470e20d4cc298c7d341042643d246c9c49cb036492b0fa58332c126a08cb0565832ec15b641e705d6828b43ffa1e15370e829d43be60bf30f718578c2d2617932b8b758c74c62643d7868822f34c63302b166082fd412b60b5b04658572c10760d6b16f9728c6a6567a96c518c5814100a092f0bd787b44180670176c189e2ecb03609357218826443e026367048a87b8c14ea169305f992fc4fbd5e431a973828c418fa167d0b4987b8cbecdd831b3ae8a30d2062178b0f71823cc126a0a75048a90c6b206315b138b182a0c129645e70b528304c3b1a0c3104299cbab5fa3090b058587b8c17c6178b0f259cc9476a9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa198c4cceb26416f608cb0fd587c6d4232248ad0ccc7e84a4ba82990ef8879ac12d60d6b0f048302412121e61056587b2c2b96178f055d8326c17b60aab0fc287994c5fe0d4d74c8832c43b8a098d0f9e911f42ea20ccf0b2e87c8c3eb2a308c14cd497456861df10f3085e3c3f0aac998521b9b843c120c090484827d42b3e16e52f8889b6c3d3e17e1066787d65ae321e65044d8326c2d360acb0f6582f2c1576087b057d832ac3fb6c8490afe832c41a9a17230ad185d44131a1f230b2ea8c23ae330a4305e285c8c3e467217568c833a43cf20cb10455832ac15961ecb043d82bec17b615fd06a68568c131a165d0b8c82b243e027367050a827447545ad198ba4858a42e32086b0b2e82b2c3e7a1ddb74c8694662b761dbb05dd85eec11960acb0f658572c1356086b04b582a6c3be228230f048798542331e650b14879e419d1fe19faf4827d42bea159f0b72af0643c5e15f90f3ea2864197a08bd640c859742dba16e90f74878a42e92aa190b4c85e3b54332b6757e894bd3143315bb0edd82eec11960acb0f65826ac10d6096b30ea87ba378339819460c856ec11960d2b0fe88a08b18330cbd045eb20642dd2b81904658576cf78221d974c88af0b70330c6b04ac831a330338be9065eaffa59033166b0f35825ac11960acb0f65826ac19b6082b055d82f6dcfa1bfe98b7487ba4139251172fe0b3fa63c8a0a516df48799411360c9b056587b2c17d60cab055c859e41961dbe98f3c831e419620ab93e25822ab17d30b950edd82eec2f760acb0f658572c1056096b054d85ba43dd209c90bb08791450461e790f327d7a7cdc2a9913fd6757a7865208d6caf4c310c17260a4b6cc8ab7830bd30af90682b12c411add9e9af2d82ffc3ffe0b955054b92a5e7521ec704e38771c178e16270f138249c114e0ca70b538269c2b4e1da70f7d82c9dd752dba96c3494cf53ed2089d0b4e8a4b410760c3b051da944411960acb0f6587cac2cd61f1b065d856ec16561d9b042d82b6c3b56179b2217877c43b2a09f5134b87c9c2dcae8e90b93bb3c44db60d4d1e6ca9b041a121ef90f3282f14144de8e98400b7da42fa21f81058ab83a4187a084d05ea783a61002715d0ba2879943cf21641067477da66d8a0800cfb4c2004119a4ee750b4a2da42b760bbb046587b2c1a56083b0655825ac3b5a35b30b7487ba43f52506504a09fd9316d30cbd045eb65a41196166b0f8d8576c197616e927d3830ec14760acb0f658346c3b561f7b4700baa44c0b6c8490b1e986b43cca1df10fe2879e44d2dd969866d820ec16f6705b354b93e9c485a1e6b0565a9444157641e6d0b4c23342c5aa4690465820ec3d760b7b47348e4ed4a22f268c734c20043b760bbb056587b2c12560cab04b585ba43dd21fc90be487e043f821eb106588ffbc5d35f269852182e54197a08bd382da38049f4e0b5d23ec878f413ea1e6b04b58298c2cc60acb0f658353411b60c9b684887a3348d308cd0b35856ec3dd208ed065e761a6119a0a430fa58332c2d961dcb046582b2c3d960bcb0f8d8576c197615bb056d826ec3ef61e3b14969dc9ca1ee0cbd045e91f6483ce162d0f1e8298c2cc60d4d0f328342467fddba98fffacaa42b8deba98fff82be41a0af1510ae37cea6119a0a4305ffa8aa4135a0abd0ade876f4177a16230f118331c2f2e085704fb85c7c2ebe1e7f0f7f85f0c3bfed2a90fefacaa4106e0d050b50827d4137e16e573548232c3f961deb0aed832ec2b76237106a6a3aa43d5e15f9536089b6c2e7e1dd5355d961f31d533363069882ae42d721e092e6a79aa63e960c2b04d587fad95521ef905b78afcc47027a67060872aa74d8226db11c085cfb655308315a7874aa7785208375a7887f7b45538c914ae485b7c1b0e1db705778205c2fbe0c9f060b87b7c2dde0bb72df5b0ca419ade4a98bff87ffc11fe0cff05238225c192e0d7705bb87fbc103e085f0adf876fc154e5beb61948575b415317ff0fff821947202db5105bd87dec11961ecb0b3585b2c1476a729064b82dddfaa20aa6d394c2ffc3ffe0ae30aff85d1c2b2e1d97057b85bdc123e0d1f04af831fc14fe09a72df585f5d865317f9545860ca610020bff0fff825d57052ec29729485e04180e16f70efb82f1c15c69c28f294c2ffc3ffef1290eff87d1c3b2e0d1f06af829fc134e5beb047a85f5be25308010fff82b8d145209870ff3833bc3f3e08df05408349c153ece290fba8235b9c530d050b50b9b843be209ab0bd58232c17961f1b0aed856eccc8608fb05a6b61243e7a1dd514f6628a6bcb61fff39e78290d385216230f118215d785208f5041b6f0a61a0a16a15e60670a72b92adc8f614c5ffc3ffe0cff0b238325c16ee081f062f876fc154e5beb0aeb87dd4cbc1b8298bff8aa759052fed15414ec904111dc8298fffa7f2415c6802904c387f9c19de1f9f67e48349b00531fff6a8885f1c2c0ec3c8cfe4c2ffc3bfe0d5f7b0873f26100208cd61e48259411ca0ce50b4382f9c136e1f6f0bcf8797c3ebe08df0540826041a5a1f2d0f07b660411ae81e1054f9bd858c21c3c9ea888263d8392d5110f33a902411ea1656d6e4c5bbc3dbe0c1705db96fac11ea0cd6cae4c56c41886aac90fb882214150a16850b8385b9c13ce0cb70b5b85dbc17de0b1f60e496fad039216f505ab70727aa220c0ec0e4c29a4b7d645eb05ab85fe5d9221eef53a485814100a09af28b385f943da20c033caf82cd42e666e1d0f718dccc1366475ed564c7d35ea920b650fb2830b4150e1de70bf3856dc11de1d9f05cf858042b9a8d49053496fac8bd6509b0bfc85bd5d922169f53a485814100a162f0ed7a7d2411a20ac50b448300c3b1acbd10bf987fcc10160be30ff18304c2ca61f530659937fc2d520878cfa4c7b4418060a750ef982fcc3dc615e30b4985e4ccbce3b80d3a4dd8acb4b6ca313015aad243be2d63106468353356930a4361a488cbc189a0cbb05318232c117a083b149670d2619b60adb046582b2c199615ab061d92364525aa710c6a4f54442c1d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ecb0aed876ac3ef6e2055902c5f54bfbaef8131267881617fe76b7069fa384417bdfc0585ff87ffc3d8e1dc70b138249c114e16a704d38569c3df690056ffca47e5880b1dd91496a03e414761e3b049e82cf43d960bcb38b6876ac3b96533d3f52640163ffe15c772e885fe414d21dd929e7b12c3bff3d1f90eeca03e4186aabf90f95822ac155608cb05658572c3e96082b06b594cf43dd2676d4dfcc2004172ac8f8d5fcc2005fbf2533d04d887ac4fd4a095104d587e0411961fc130f37f7e63e960ccb0b658272c11960acb0f658572c3d36165b0aed856ec15b61dab052d877c414860c8d0b288253413620c4d0531834d42e7a682f4570747e63ffe91f98be382fe5d5f2e5790b6c82765e5f208270fe383234aeda1fff05939157d8df2082135aeb9be62eea9d813ca171be63ffe7ea56e3085dd42e4e6d5b2f017abe63ffe17d52feebbe04164df2f98ba68576c3bb60bdb046582b2c3d9609ab0415832ad18c27ea4ce7cc2f643c6a80f8d67cd1cece45680f8c67cc7dd58961f4f986ba89b6c1366455f0f71830942dc63c992f9e7e3e62ffe722b0b23763e6148609b10b048ad8c1299c8f98b2082d8311f3a6c142307c3e613ea2206d87cc2ffc2ffe1fff0b7f85dfc3c6a1ea6c07cc233414860bff0bff87ffdcaf20cad055685ab43b3a092306918251c168e169704cb87ddc143e165f0bdf85bfc13fe177f0f5382b8c3f1221f10add8232c3e9609ab5abc82a3db3020bd71998a470447020975368d82fe5e7421ddedabcd6fac17aeb2a90eef795e62ffe1fff533c859952d02a179067f8325c16ee081f062f876fc154eec793e6b952d413127d90d0bcc2ffc3ffe1f890bc4bcb043d8e1dc70b138249c114e09a70ad387bec164e16f50bfcb0f434cf3832956dcbb1e50772bc79653c87adc19ded5110507729e63ffe9279613c87f9d58f20d26c93cc7ffc14ceac7905e3709e7aa22be110f33ab1e378f309770fcfb54443e1dec79ff68b01e358f317ff743cae1e5a8f2fed10aeb751e70772a0794c3cb384415c6d9810f07b76e370f30a376cc08295b30f3d07904007a1e610020831603ca81e415c6ffb9683cc36041702d5110b03681e617fe9fb8e03cc5ffc16eea828ffdcc2ffd0772efb94fdcc5bdd3f91efb9840082335bb7209650b4382f9c136e1f6f0bcf8797c3ebe0a8104c0834b43e5a1e0f054fb0ee43cc21df104d58232c2bb60b3b6308857d4d3a1c3b9d83085e3b077308cd0f56826b56a21ddb9cae482eddaa22090ed6dcc2004119a0bff0bff87ffc14d2d9e904b2823942b5a168704c382f9c3fce09b70fb7833bc2f3e1f9f062f8797c1abe1f5f046f82a0413020d2d0f968349c15c685e96af485a84153efe190b4eb9965c1720baf0f7c8ad0d457209c90b22879843be209ab0ad58232c1596166b0f8d829ac19d21e650b2c831a34573b9d90f22b9b8414a209f50acf85b944db61e9f645cb92e43cca17e10fe282425b171e4b98f8d8326c11961ecb0695832acfec9d8b9852182f0c109a524306a6722e612360b1b046587b2c4916172b0fe8782e767b217250f9282294184a1e2549ec82fc5cdc21e450528827d42b3e16e50f3085e3c3f4209090fb0ab4e411961deb0f8d8576c3f76248b0f32835342ea21dc5053c82634199e0ab9757087bf43dc61f2304d9b08e44db61e9ed69cc290c185609ab0f758336c16f6ee39044d82a6c2d360acb0ae582f2c17d60abb057d85eec3fb60d4d317f82634109a1dd50bf085c8c3e7a0ccf0f919445de07217493d8b7b8e614861e6505e2877142e460ccf060887c8d84721ddb05ed85f6c15961ecb0ae582fac15760cab0bdd832c414f28d41055c85d242f7a60bd53ec708e7d3220d4d04c6a10e4159608ab0f35876ec19621f3d0ba8879e42cbaeae1067487b8c2e925314c21cc2fac15760afb781c85d2413728d41305e8a08c3e79f0398fa68310d1fb2165d0b8c82f4c3fa61ee305f18242c1496cbd905458770cf6965244c7ecc7cf42b4628230bde85d45f7b2eae0d3ecc7cf42dbacbd97decc7b8c17a6178b0b8c85c0c12ba7366e5ecc310c149677eb4af46cf665686e9d949ecee7641392164515e0859ac11d61deb0f8d87eec19d21e650ef8856a418f20bab045c832e42b960d510f7e87dac3eba6d26dcecc2e542ec22bc10fe57a7662b620a4305f8b9b843c8a0a5104fa8567c2dca5801136d823c43d3e1fa10f30824243ec217e10bc78333c3eb21ec5566c856ec3b7617bb14118232c159615cb0ba882dec17d60a9b0bed879941a9a0a7905e28263411720ab90b9185d242f7a1f23672cb9564e42e5670d66cfe36411961deb0f8d8576c49161e6574c8829e43e7a5117055c7e36614861eeb05bdb9d64159608ab0f358226c3bb60cb10f3283535d32217510f3c82f14131a1f3d067485c8c2cba17490f91a7964e42e1ee30b8c83495d5c1e75986218290c17d60abb057db21242e461f23390bba5643e7a15a374c885ef417b61fdb0f6582f2c1956169b065885d451a82174972ac85c6412ba7367672c8320c171ace010bc57956618860d25059285a0c2f161ee30525a6645d5c1e959862185974a22e7b170ba485c64164a9e590f718242c149652f50ee187ff413ba95e8cf2cc222c951a7b4b39b3739663e9a73671d518320c182a783d0bc5799663c5e15f97d2ca946570b1fa5985d7b3165cdc209f50acf85b943cfaa6c12f888300c4db60c830ae882b143d3e1e610bc787e143f4217e1066787d64cacdcc598ef8826ac2b5608cb0565878ac3e560b2b0fe89290c5d360cb0dc2cd49745686d5990bf48290dd3321e610fb08232c3be21f1b0fad8576c2b5617ab056582f2c145608fb7acc87994118a0bc50ee285c8c199e0c110f9187d743e7a16dd0eea82d34498a09f50acf879f43e020a15054a87d057b320aa50b4185e2c3dc609d3061996d2b7b334261042c87b8c1466178b0af18592c76a9f59985218b56c51b5d59985ca85e3c3f0a1fa174cc8232c3f96166b0bb0878251331e99984d58336c16f6) (ReplayFast.packedGroup 6 0xc4b0c872c7ffc18ca1f89407c87a9dbec9ff658bffad69418bddf6585ff87ffd4ecaeea50fc485e24a7ba1ec70ee38589c124efaa4d3b2c5ffc3ffe08ff067f8291c112e0d770ff78217c2b7e0aa7763c9978417120a694c3278d9617fe17ff0fffb819416fe177f0fbf823fc19fe0a470b238225c192e0d7705bb87fbc103e085f062f856fc3b7e0aa7379dbb1e4cbc280f9053485f542c6a163f6432a61942d42ae650f7c857e42cde08af34769a604a6aa1df0d732ee994e6e2576d04d887ac42eeaa6652f0ead2134ccb17ff6202832fc2dca9ac4dd32ff194a96a0b3d054e824f410761e3b36269c5b411960bcb04d8859ac3b96e46506747f1962ffec465046587d2d18ca166f0bba9027318cb08013476826c43d620c5136b47919610020c511531711963e5609b10f5883144141292a4cc32c5ffc2bae17f9467c721962ffe0af90682820142bae8d110b377819617feacf95442bba956b4aa5a5057c85e9501f2b0f929ee97f752f4a9cf9053fbce932f4b1fff0f638771c2c4e09270b538569c3df60b2745d28571d3da2b1d0c5d2c20c5d849f3a585ffa73e4c49a15ff0ba38565c15ee16f7048f8347c12be0aff7ad285f5c1a0ae4a50b477d6978622e610dad2c2ffc3ffe0d5f4e7c8349b4b4b0bff0fffb06943d8e1dc705e38589c3c4e092704538329c2d4e1ea704d38569c3df6802548027069617fe9cf90b7b8347c2dfe9aa57b527ba9617fe1fff0effa73e43b4df6a585ff87ffda54a1ec70ee38589c124e08a77d52c269c2b4e1efb480266a9617fe08317612a73e43bfe16f706afb4a961a06f944c952c20042cd61f1b0b74879943b821659268a7729610020bff0534b92942df209f904b782abc2fa21e510fc07929617fe8625055787815c44a0bff7ca2b94942d7e16e56d9282084164233310fa58332c2d9608cb056587b2c3e561deb0f8d8576c16561dab0fbd835d43be20a510f2285ac43fa263550f3287b643c2276b72fc176c961002f3253b6787ac4a6aa1e5119c27cc963e5608cb04d5835d43be29d25407c97f744db6455f0f3092c0b3a4b0bff0bac87b6415b2094f05e79157dcc4a26db2fee79496119a0d51047eb0494666209b10f95822ac155616ab046582b2c2b960bcb062d8796c11760d7b471270496119a1f4b04e58232c2b96165b059d859ec14b68e25a84bad004183a099d06b695b63cc4b0bff7c30bd3e41a7d862585ff8340d144a16bf6bc2b95e414ca17a57ca26289617fea22504b783015610ae2258532a7093444bbc250532a03e4aea25fdcde12fe5142f4a9c25d902a03e3d84b0bff0fff87b1c3b8e0bc70b138789c124e0d2704538329c2d4e1ea704d38569c3b4e1efb0571a009415f217a50682a03e4b7ba17d52feebbe05258180258fff8340d610a1f2763e2b95e4764609d905fc87f1c3ffe0b7505939157d4f8b6d5b737c71f1614861fff2fee830d4164e0cf50b72a2e14764617c75462aa715eb8a533d0fa58332c11960acb0f9587c6c2bb60adb0b588582414123b6304a67d7163d621f2b045582aacceda08cb05658572c1076082b06b58a4b537f21ee8d4e2c2005118aeac563628232c1a560cdb041d8a4b5dd8a09b105559a3b42b960d6b18497bb161412b48504b5835ac3d9615cb064d82f6c1556d8f90f3271b163ffe1f2b29aa8309c2bf29ac5d36089b6bd58b08cd052187d2c199616cb0ee58232c15961ecb05e587cac2cd61f1b0aed856ec1a361f7b0f1d826c4525a1609050485ba4129a1e650f31879e43f8a17230ed4879643b5a0b5d0b9e6a3173e8af0c54462c20855e89f0c58ef8826ac3b5608cb0f6587cac2cd616cb051d826c4525ab484cfa2d2874e6e2533cd7a2c7ffc1262d5450bea97f74186a0b27067a85b95170a3b230be394cf43e960ccb0b658232c15961ecb0ef587c6c2bb60adb0ed587dec3be21fff5aa287be42bf20a270613879143ccaaf8105e290ed36a8ba6c10f4a75517caf23b2305fc87ffc164e0cf52bce7e51617fe9cf90aff85d1c2b2e0af7048f8257c18fe0a7f057fac2142d7ec4850418a9e143b4a3b230f6c82b6417f2094f05e7b5e150c8a082105ef833d42dca455f4ec087a530c8b9445250eac9143e9616cb046587b2c3e5615db0ed5910bb648b08010ef8826ac11961f2b04d887a44d8520bff0f2882abc3cfa661705998578c16ea0bdf0ad9a3e13288b0a4305ffbde1411961f4b061587fad7f0a1eb10655be1843d960bdb0ba682d345a620c6305ba922b411f2096f7b4482f7b7f0b080157c2be1843b820c10d7c2c2005c08209b0c7c2dc7fdcdf1f7858f958576c4495d785afee9893419ea88f8d3c2c2ffd01f217d52fee828d4c49a0cf50b72bce142d1e8b8585fca23e3e70b08010466829a42d42ba854ac287d2c11961f2b0b3587c6c13621eb10504831443cca1dc1268a859653a0995858400823358d0a1f2b05558232c2b960c2b041d835ad030ad1850b7487ba47d029684e8c2c2334d13a0b6d06748fa04722581858400823359d0a689d05b6833a43f82220ae742c2004119a16e90f7487f052d0b1f810fe49d1b41821c6858400826c5c0821eb0dd42c2004119a0bff39b8877c4135608cb0f95859ac13621eb15a429a27416da0ce90fe087e043ca20aaf0afca9b04112a1e95040a9e873690b08010b7487ba43f8209410fc07121617fe17d7730885fe415ea0a690aecaa2c3510b0bff0fff8765d39f209c6d842c2ffdf80a9cf90aff85d1c2b2e0af7048f8257c18fe0aff538285f5dcc2217f9053485765896280f90b7a989334e0bbe050534857642d425beb051a989359a0a7371040082334aeda7ea504d887ac42eea09ab04a88232c3f02166b0fe0a74162dd20ce905b69a2739a0b08cd0521832342ca209b10f95822ac195608cb056587b2c18b60cdb0f2d821ec19360bdb04a68313417861e630f32834d43c8a8ae104da833b413f9be0585ff85a3c17f296050f95832ac11961ecb05edac814b74d96058400ae814666209b10f5882544d851ba058fa585b2c1196))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa885064b78c562ffecd1505bb70c562ffeeea5067f7f45617fee611670885a3c13ea8b850b5f7345617fe1fff0b7ba73e4178dd51585ff87ffc14d23b23407c85f5561f25fdd29ee85935122a16f70f1a82f1b122b1fff05cabfd9527caced10f1a87b1c3b8e16270f138249c194e15a70f7d82c9c3e4e16e57a0a82084a67a0aa10b9887d2c2d9608cb0f6587f2c11d61deb0f8d85dac3ef673f10f7c857e4144e0c2706b08290c3c8a1e65463082f143b8a09c90b9182fa413720ca304cc7d0563ffeff654df2bc0543e961dcb046582f2c2cd61e3b1496883bc3df215f905139b674184df0159077820043ffeff650f7c857e4144e0c273476829443c8a0cb10be887e041792a7e50f74833a4525a1e7932ce820eb4fcb1e6b04b582b2c3d960beb064dbd50337cb1fff7fb29e6043ffeff650ef89a604813a0a26c9f2c2ffc3ffe15ff057b8247c1a3e095f053f82bfc134e0bdf0b50b6794f1ca0bff7fb287be42bf2096f0557ae794bc3a6d9cdcf2ffd94f339d9e5846682ffdfeca78e50f7c857e412de0aaf7f729b674d13a096d05b6b3fa419d1fee5ffb2859ac1ad608cb0ae587d2c15565924c772c2ffc3ffeff6571b28219414ca39010571a03e416f6177b0fbd823ec2bfe17470acb82bdc2dee091f068f8257c18fe0a7f057f85bfc134e08cb056587b2c1796624d051a87cac2cd60a2b0b65828ec2f56a8e5199885dd413621eb16e5285a3d030a1df0d472c2ffc2faeb1d10bfc85bd414d2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc6505328ec8cde76e36504baa73e43db215ff0ba38565c15ee091f04af831fc15fe094f05efb865617f2612353e27065617fee315407cac3e5f1f28095057c87e9410cae36504baa4a55d8f2b1d1670897f74a7ba09f50faa8881cc49a9cf90aff85d1c2b2e0af7048f8257c15fefd14c94ac5ffd862a0a690682bd25411fe0a47044b835dc3fde085f0adfb12c42badf49585ff97f74a7bac8953126a73e42bfe17470acb82bdc123e095f057fbd6942fadc8958fffb0c543d8e1dc70b138249c2b4e1efb62588571b012b0bff0bff87ffd862ad3150b0887b1c3b8e162704938229c154e09a70ad387bed21ca8ee5061a825d5162a9005618ab4c5413ead514c58af8c5563a2f0f9670874c562ffe) (ReplayFast.packedGroup 1 0x5ff87ffd832a17590632829947646e36504baa36543d8e1dc70b138249c114e16a704d38569c3df609d90fe3b8654164d8d9585ffb06542eb2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 100 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 100 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 104, 121, 141, 143, 155, 158, 193, 200, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 104 ||| 2 ^ 121 ||| 2 ^ 141 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 214).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h141 : (2 ^ 141 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h65, h77, h87, h104, h121, h141, h143, h155, h158, h193, h200, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L1Data.last (assign p) (Packed313Bank.L1Data.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b52 : assign p 52 = false := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L1Data.block (assign p) result b1 b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b100 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  (Packed313Bank.R0.main Packed313Bank.L0Proof Packed313Bank.L1Proof)
