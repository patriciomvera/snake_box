import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(11,false,true),(62,true,false),(59,true,true),(26,false,false),(12,false,true),(31,true,true),(55,true,true),(7,false,true),(7,true,false),(21,true,true),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,false,false),(62,true,false),(59,true,true),(26,false,false),(12,false,true),(31,true,true),(55,true,true),(7,false,true),(7,true,false),(21,true,true),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 9329238147) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 37935634227203) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 23641312026627) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 97316511015049)) (.fork (leaf 97316510998665) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 46731190542357) (leaf 46730922074117))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 87421443301511) (.fork (leaf 118208171548823) (leaf 118207768879239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633))) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 12550660251)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 56628540203047) (.fork (leaf 88859811120682653817520134) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 106114751783081))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 1515577) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136616439954784637960077444)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61028197556295) (.fork (leaf 100949364581849158054887438) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405532717255))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185)))))) (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))) (.fork (leaf 64327672045651) (.fork (leaf 64327135158341) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704738771093))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263274913940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 142662397308512430458568904) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 123710025212121) (.fork (leaf 141302345490653) (leaf 141302345490649)))) (.fork (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 140204310323415) (leaf 151729562424653919393988790))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8255266875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019293)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768221) (leaf 139105067245789))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 141304358985951)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 154751987681179281534091488))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4227361) (leaf 4292897)))) (.fork (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4276521) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4211023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4292945)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4440509) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4440533) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4522497))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12214951990)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 38924746820))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934)))) (.fork (.fork (leaf 39998783592) (.fork (leaf 40401535092) (leaf 5538369))) (.fork (leaf 5620389) (.fork (leaf 46176444995) (leaf 46847615557))))) (.fork (.fork (.fork (leaf 46981849669) (.fork (leaf 5800635) (leaf 5817021))) (.fork (leaf 48324190793) (.fork (leaf 48458424905) (leaf 49129595467)))) (.fork (.fork (leaf 49263829579) (.fork (leaf 6079197) (leaf 49935000141))) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513)))))) (.fork (.fork (.fork (.fork (leaf 6243057) (leaf 51277341265)) (.fork (leaf 6259443) (.fork (leaf 6324987) (leaf 51948511827)))) (.fork (.fork (leaf 6341373) (.fork (leaf 52619682389) (leaf 6349397))) (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6595163))))) (.fork (.fork (.fork (leaf 97) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (leaf 4496334851) (.fork (leaf 4496351235) (leaf 10939834499)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 13087563907) (leaf 11545744547843))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 77524764762243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 22541666164743) (leaf 22541666164741))) (.fork (leaf 40134926082057) (.fork (leaf 79791760605864921497911300) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 28039358603267) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)))))) (.fork (.fork (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942))) (.fork (leaf 118208171532423) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 18143619751945) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 2080612379) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 1318945)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 124806046703747)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 128154696997159993552978084) (leaf 59927477723179))) (.fork (leaf 103915460010125) (.fork (leaf 1433647) (leaf 61026049810471)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105872015)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446953) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 65424633258007))) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93696104730988573316399126)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542169)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 35738221912093) (leaf 68723839311901))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 12953559225) (leaf 125908377247941)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 128106595147973) (leaf 137826103662177163849269384))) (.fork (leaf 51132727140421) (.fork (leaf 51132727140365) (leaf 100344827939107644646129676)))))) (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130306960629901)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 122609439695047) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 121510330785941) (.fork (leaf 119311307415701) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 65426781003799))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 66526426882073)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 123709622493385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 1826911)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025212113) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003))) (.fork (leaf 7181459491) (.fork (leaf 6644326435) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 57731273482279) (leaf 65427854876711))) (.fork (leaf 131407143526599) (.fork (leaf 62129454243881) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 67627683438643) (leaf 138005018599635)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 152334099125940578825339064) (leaf 8255332411))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 139105067245805) (leaf 4243715))) (.fork (leaf 4260111) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4260121) (leaf 4243739))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4260135)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4292907) (leaf 4292909)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4260161)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4260169))) (.fork (leaf 4342089) (.fork (leaf 4243789) (leaf 4227409)))))) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 4243795)) (.fork (leaf 4325715) (.fork (leaf 4342101) (leaf 4342103)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4260191) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4358513) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4473221) (.fork (leaf 4473239) (leaf 4522397))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4456871)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4456905) (.fork (leaf 4506061) (leaf 4489679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4424149)) (.fork (leaf 4473301) (.fork (leaf 4473303) (leaf 4489709)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 548875))))) (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 11677319187))) (.fork (leaf 12080021523) (.fork (leaf 548883) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 11677884462)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 117659824472116) (leaf 12214755382))) (.fork (leaf 876603) (.fork (leaf 942139) (leaf 942147))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 7 (by decide))⟩⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scIncC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scIncC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scIncC 17 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe60f6683b340d98359b05660166873341998099b8233003343e9a0f4c074d86d302d3406983a9bc1a980a9a194d04a600a6c3c981c9a064c1a4dc1498049a1c4d06260226c1098009a1f8c0f8df03c60dc682e3407183b1b06c602c6866341318031b87a303a340d1a1a8c0a8d80a3072341918091bc1118011a1f0d07860386c3618161a030c1d0dc1a180a1a090d00860f06c1c180c1a1a0c0a0df808307034181a040c080d800307fd41fea07f41bf5c17e807ea1df506fa02fac33e813ea01f41ef5e0ef406f50d7a82bd00bd61cf40cf5027a047ae00f41f7507ba81dd06dd60b7403750eba06baf815d065d412ea01741e75839d019d434e814eb809d071d418ea04740875801d07ed41f680f6bc3768176a03b50eda06dac0b68336a09b401b5c3d681d6a06b50d5a055ac0568396a0cb404b5fc1168016a1f35079a039ac3668166a03350e9a069ae05340935009a878d038d606341a35051a011af0e1a061a810d41068006b0fea07ea81f506f5705ea01ea877541ba80bab0cea04ea807507b57c1da80daa1ad5056a016ac39a819aa04d408d5c01a83eaa0f5503aa0daac16a806aa1d540d55e0554195504aa8055079560e5406550d2a052ae02541c55062a81150215600541f9507ca03cafc3728172a03950eca06cac0b28332a099500ca0f4ae0e9406950d4a82a500a561c940c95024a044af004a0f8a83c540e28362b058a018a874503457028a048a804543c281c2b030a0d0a828500857c3828182a0415040a000ac3fc81fca07e41be5c17c807ca1de506f202f2c33c813ca01e41ee5e0ee406e50d7282b900b961ce40ce502720472e00e41f6507b281d906d960b6403650eb206b2ff02b20cb28259402c83ccb073203328699414c804cb87190319408ca0864006587e903e940f48374bc1748074a1da506d202d2c3348134a01a41ea5c1d480d4a1aa505520152c3948194a04a408a5f00520f9283c940e48364b0592019287490349702920492804943c481c4b03120d12828900897870903094084a0824002587f103f140f88378b82f100f143b8a0dc405c586710271403883d8bf0762036286b141588058b0e620662813141188018b87d103d140e8a1b440b4580d1075141a880a8bc1288028a1e4507220322c3488148a02441c45c1888088a084500220fc2c1f080f0a1b840b85f01c20ec2836140b08330b04c200c287a103a1703420d4282a140508390b0642024282210021787c103c140e0a1b040b0580c1074141a080a0b8241004143c0a0e0406058681028140408380bf830101014100a00041ff983fe01fe437f20bf803f9c3bf01bf205f90cfc04fcc03f03df20ef806f9e1af80af9017c873e033e604f808f9007c0fbce0f7807790dbc82de00de61d780d7902bc0cbcf825e005e43cf20e780679869e029e404f038f3831e011e410f200781fb983ee01ee437701773c07703b720db902dc0cdcc137003721eb80eb9c0d7035720ab9015c0e5cc1970097208b800b9f87ce03ce40e721b380b3980ce074e41a7205380939c02703c720e39031c0d1cc147004721c380c39e04380839001c87f603f6607d81bd905ec01ece1dd80dd902ec86760276601d81ed9076c036cf86b602b6405b21cd80cd981360236401b03eb383d601d6436b20b5803598756035640ab032b3c12b002b21e59072c032cc34b014b202581c59c18b008b20859002c0fccc1f300f321b980b99ff01cc0ecc836640b30333304cc00cc87a641d300d3386a602a6405321c980c9981260226401303e33c1e300e321b19058c018cc3a301a3205180919c02303c320e19030c0d0cc143004321c180c19f020c040c800643fd01fd303f40df482fa00fa70ef406f4817a433d013d300f40f7483ba01ba786ba02ba405d21ce80ce9813a023a401d03ed383da01da436d20b680369875a035a40ad032d3f04b400b4879a41cd00cd30d340534809a438d018d3811a021a400d21fa80fa981ea06ea417500753c3b501b5205a90cd404d4c03503d520ea806a9c3550155202a90e540654c0950115200a81f29f0794039486ca4165006530e940694814a024a700940f14838a40c50345305140114870a030a7810a020a400521fc80fc981f206f24179007938772037240b9219c809c9807207b241d900d93f86b202b2405921cc80cc981320232401921f480f49c0e9036920b4901a40ea4c1a900a9209480149e1e480e49032486920292602481c4906240224e084800490fc483e201e261b880b8901c40ec4f83620162433120988018987a203a240d10351382a200a2439120c8804898222002243e101e13c0e1036120b0901840e84c1a100a1209080109c3c101c1206090d040504c041038120c080409f8202000243fe20ff007f186fc02fc407e21df00df1c0be033e209f100f80f78c1de00de21af00af1e02f01cf10678813c023c600f01f7107b803b8e1b700b7101b8875c035c60570197104b800b8f879c039c40ce21a700a71809c071c418e008e3821c001c43f620fb007b186ec02ec407603b63c1b600b6219b104d800d8c3d601d6206b01ab1c156005621cb106580258c116001621f300f31fe07301b31059880cc074c60d3005310498804c078c707180318868c4146004630e180618810c020c7800c07f441fa207d01bd182f400f443ba01ba381740674413a201d01ed183b401b4435a015a3e02d01cd1066881340234600d01f5107a803a8e1b500b5101a88754035460550195104a800a8f0f2807288194434a014a301280e288314011470428002887e441f200f230dc805c880e407647e0d9005910cc88264006461e900e91034886a402a4701480e48832440920112300480f8883c401c4786c402c4406221d100d1181440244402203c2383840184434220a10021187040304408201023e00101fe107f081f806f860be003e10ef006f0e05e019e104f0807807b860ee006e10d700570f01700e708338409c011c300700fb083d801d870db005b080d843ac01ac302b00cb0825800587f0f3007308198434c014c301300e308318408c010c3801807e841f4207a01ba182e800e843b401b43c0b40334209a100d00f50c1d400d421aa00aa1c054039420ca102500450c01403e420f200721f0d90059080c843a401a43029004908048078870710031086884144004430e100610810802087800807f041f8207c01bc182f000f043b801b83817006704138201c01ec183b001b0435801583f01600e60833040980118300600fa083d040e80368382d000d043a820d4005418250005043c801c83c0c8034820a4101200e20c1880088208400041c3f001f0207810dc005c0c07003b020d800581f0cc004c0806043d001d0303400d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdc90e4c258c19d237889764c32543fb936c99b708228a4d93085911288ab2616061fdc9964c2a6c1d8d22c987368d64279930c010fd38319c1a36089b062d87c6c10623f498748825025e930e030fee4dd2613da0c9c93a4c346c3f4d3b4985298ad2617d622f099a4c294c2f260aeb0b7585dcc3ee60beb070d824cc1aa521498659820ca7c9308011710826026c93091b0f8d8346c113608c70633895027893170506dc4b12664e217929a24c294c1aa60a130bf587dcc19d52049857585dcc17d638b09bc4c5e4c1a7a16eb0fb9829aa67131fff0bfa82fd42e3d2d898fff8285c141a0c969cc4c7f4453132bf104c34c62619ea0a431f44c7d544dc208a29b44c2e541599268985ec85f641b860a509944c294c43823c8991908354a5913177306b54d22615d60deb0bb987bcc16160d0b1b844fc267c6227311b84ca4c415e12709874e838f4147a33098bc988c2650a208a29e84c30046742089b0f8d825041d220831062d8256c1a360a9b0fd383b1c7b412a09858d85c6c11b52209844d8d90278131fd1041885d445161240986a88250270131f1b04a04a02616ca09809804c398c1a7920099dd88294a7fe322f105294bfc618920c5105ed87f4457e30d1b062d4cfc614da0cb291f8c818414b53df186918a1442f2535f18bb9833cc17d61eeb1e584c7c617b60d3b0624837b42ea21f289378c38243fb217d904148294245e30d4306a94f3c614a60b73047985dcc19e60aeb173887fac58613f71874e8d5c43f7a0b930575837ac2ee61ef305858342c72e135719f1889cc472e3293106784a5c63f9217c498b8c22c41302097104444b9c61d3a0d6b05758348c54e31fbd05c94c9c61aa60aeb1e38c5dcc17d52c71852989ec41ad5247193d885f2a70e30a530479833cc3fd60d529fd8c7c2c1aa61ef3060d49ec62ee63bb185f58354a57630801070483a7414ba0bab0fd5831ac2ee60cf30f798282c2e1616f31498890c475630cf105788cac611623f3104444f2c66e6217929658c5e4c187a0a5c9258c5ed4126938b192e88294a51630d9106244c2c62fd60d529058c398c14b93f3184b8832c41301373186318354a4e630a5305058382c1a161773067987bcc17d6176b06f58f0c252630e090654822a411113e31852982c2c3e1617730f79835ac15d60c1b1e18c348c586317931a18c28cc1aa52431840087e8418c209809818c3a7414a60b73047985bcc2ee60cf30f7982bac3fd60c6b052e85e4c4ba3086306a94e746133a312105e18fe4243a31773067982eac17d6176b13e04eb46133a179505d0833f41ae93cd184ce82af471a134d1848582bcc105538d184de832ca51a3099d055289d442f860d750f7e824e24ea30c0104ce8394c3fba215104198d1441b0a17e5052c825041d42083890a8c30043f860d750bd982684169a1f949528c7d0c10320ed89128c267410b21f7d06cc4d1461ca60a6d0f9985cd250a33ce10f754c1463fc60a5c9028c318c2f253f91857e85eca5f230d65052e4de46672216ea93c8c5dcc15d53b9185758ae462ee608ca99c8c7dcc195523918461832ca7b2316e5064a823526b23095b1ab082a6c14da3191876382a7243230c011388839b467420a9d044d8331c1d8e1f1b076d85c6c15360e3b04ad83b241362094104b0837446e2308a1060449c461802391104b08338412821f1b16f08226c3fb60c489c88cf04456820c9d06048231c1d8e0d1b054d82f6c12b60c4907148374278230e5313f08312417b60c3b068d8266c118e0a6717f0c2a7414da34e093f0c2ca41a520dd106048396c7bc3089b076d4b7861ca6091b0f8d8346c113608c7063389e8467412ee18f9087f426dc317551370c5dac19e61fca9570c37b43e5132e185218228a45c317510fe84f38619e6176a9670ca904189134e184f6820ca49c30e530fed82fec158e0c6719d083124193a172905f682a9466c308b3041948d8611363d6185fd82a925ac3326105524d5861ca60c5b04ad8346c15360bdb0fd383b1c1892083305f68327254c3089b072d4c986128a08329130c3004133a17a50432823bc1cda0a9d1990824d240c3171b05434fe861766083297d0c226c17f537a1844d82b1a4f430c9d05368ae8617da083299d0c2b1c18ce3da1940082a725b43099d0be38369c3fba29a18fc982df418a521a1868d831ea7d430c0104ce82da42dce0d5705bb82fdc3e720be11ec08366411360aba9c50c382412920d49049948286100217210590839e26e430d6105708250276430a5318e08228a664337c1054348c863f560cf30ff54b4861ca60bdb069d87e9c48412921868d8231a624309ed05e1835d27c430c3304194b8861d3a0a5305b98db042ee60c8305418aa027843099d059e832f418a524218624820cc50430b7106a287ca24043394104294ff06108a08f9073c4df062e360cc693e0c3a7414a62dc105418870442820d5296e0c3a7414a60b230f918320c6383087306a9487061d3a0a5305418bd026d830e9d052982dcc11e616f30bb9833cc3de60d6b0ff5831ac1aa6087310a087c8c5e8309c3052e4dd0613520ba906244ed0617b60c4895a0c336c1db60d1b044d87e9c158e25419400832727283099d06818280c3fb9214184398310c11452e418fd8825026c830e5b1d40820c274831f7305b54a9061a360bda9920c260418d61ef30b794b1061802099d0f8c87df41282304186e08216240831f49054e4fe061c061f9897c0c346c1136091b076d8ae0612821771060448e0611363d8186338a0046b030e5b0fed82b1c530308310fe883274153a0b290664831224d030d1b048d4ea061b223d009540c35ac16453281857c8200c1d313c818bd88250259030d3905ec4d2061aa6248186a18321411b1288184ce82aec1af608fb0be38366410b21f7d0fee85cf446030eb9063c4f4061cb62d018fed8d4063fa225018ba88312272030c0104ce82fa42fd21fdd06e385f1c3f8e0d1b044d8266c18b61fdb074d87f4448030c4907288250250030e530539839cc1065) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd5051685cb414da083306a28e7447f4a0d810fca4c55650021fa706338346c11360cdb0f8d8895468aa2714912ac28b42e5a0d1d1a4a4d15618020c090504835c47901305585b887bdc7f2b0c771e0a8304c77220b789dcacf05418262179057548e565b2a2195114a4b6561146399512cacf05418ed3995852982bac2ee62b4890cac23e418ed3e95874e8223415260d6518284ea563f7a0a5c954ac354c46420a5c914ac294c1ad635f10bb54d2563f660e730512824942e4a08a50539824741c3a3414938ac20041c120e9d0534835a414ae0e77043b833e41ac61793057585bac2ee61f73058585d2c11120ab10bdc4c85615d621d10f754f05611f20c1305c94d05618020e531cb289d941a823de5041987e9c1a360c5b066d87f4410620e2916424f796133a0e5306c182e0c2f061f8304cb832dc181e086f0bf785f7c12be089f0ffe82ce47eca179f105485e3c16a228e58fe8838e443420c5a9fb2c3a44166a23f1041849d96133a236504ee8377440c923658729820cc3f4e0d1b062d88b8272cb099d072982f742fba0ca306d185e8c1da61f9706db8343c1cde0c1f06ae8237416be0a9f0ffe8f69440cb17511fd2c30043fa20c5b068d8246c1a76094106b887ca27b4b0c0106c08350416720c2315128e2943f1e20a9042f83a4410620c5b068d8381c130e0d270fca8208c2ea20d749c52c300418460b510fe88316c14b60e5b068d85c6c11360e070f838261c150e0927055d8289c3f2a0cc30f818216414ea0ec10be085cd417a92a2587048308c7f0a0a91062d8296c1cb60d1b0b8d8226c1a760dbb0fdd87dec15760a270f818e31416a21f290b78824bc14f208f906098333c17260d63057585bac2ee61f73058585d2c11121f05055887ee43ed208589c62c396413d20cd89862c2f8c5b4120c592708226c1db60c090694824a4193a0aa504e38266c3ff52d458bfd82a6c12b525458bf8824a41549294584ce83b545c8a0b3d0fee4b916133a08d50bbe83b52748b0bcd068f4a91679e230309922c246c3e360d1b044d8336c118e1fdb05048c5e415392045864c836627f0b0a9104184be1614123de119d049e161daa08d50bbe8ab22670b0c010b968282418120c9d05e087dc4129a08d498c2c394c17b617db068d85c6c13f608c70b7d82a94193a0bb305a24b216158217f09a42c324413620831142c8316c1cb60a2d068d8226c3eb60edb1582c7dc42fe13305872987c6c6c92089b0b7687f6c18ce33a1185483122420b0801053089de25c0b0b93057585dcc129608cb045c825e2440b0c0119bc825042f622c7905048336c15b60d1b0b8d82f6c12f61f7b0b93831241d720a790636825b410f20c1904f14e7e61c120a530bfc831cc2f893ef987368b3825df30907068382c1c1a36089b054d8371c3f4e0ac705d388ee249f31feb1aec4e3e6133a0e9b1f3c8266c12060c030fe387f724ef3086104c04ede616e6177304f94cde612361f1b068d8226c19b61fdb19d08282462f31f490624485e6572209789f3cc246c3e363649068d8226c1d4e0c671eac8ce8278f30e95056a4b1e667420a9d044d8231c198e0d7b068d85c6c1d720bdb071d8aea418920c71076448ee6133a0b2d054e832747ab239b986018240c3fb931b986358297243730a5305d587eac2ee60cf306b587fac45e23b20915cc32c416ca3ad8965cc2a9413f617fb068d82a6c7f52095b04184fce6162a0980979cc5eb41919373984d789ce610021f550baa894e416ca0b1519204b4e6147a087d052e494e61d3a1f550baa835941a2a0a5c9f1cc3004133a0b690bb48366274730a6512ec87d546bb23c710be54b0e659120b0a9a1cc394c12361f1b068d8226c1cce0c6710a44bf66121a174c9becc2bb43e3927d9857685d3277b3097106784af6611360c6699ecc7e9c106523d98633820cc158e37489aeccc70414a525d9867a82d0c14ca3e8898ecc7e641a360cba9f6cc346c5db30a53062d832ec65b13ad98faa8d34415e132d98418821643e223858966cc312416a21fd0926cc7c0c3f3138d999648256a51b3083111f8824d241b30a5306a98350c6eb30c6319a449d667b0208d515acc226c1a0d33598b76820ca46b32fe1064e4f5661ca60c53042982ccc1d66083294acc5dcc19e60beb0bb58b9661aa6365986a18228a4cb30e530fe887ca412b60bed054d820cc2ff6098505524e1663ed23480942cc282460b33de11ec048166105e2f989fccc266c3f8d2f99860082674125e0ecf07178213c3df21f3913f4835443fa20c5b052d8396c12b60d1b0b8d8226c15360b9b05ed825ec3e0e098706e387e9c1c761f7b0b9383b6c15760ec7075c8a0047c320ea106b88268478320d990fcc831241b2217e905ea87f741afa0e749f0cc5fc41b620c4918f8837b43f8a3ad11c808a20278330c01075085bc41ae20d99062485fa41d0a3ea9053c825b413c527e986008394c6ed20c890ba8837b464521fd104a08316c1cb617b105f48346c113628810f9d8381c130e1fa706b383b6c157609250fe2826142fe20d991128820cc42a20c989bb4c30045cd20831062d8396c1a36089b048d87d6c17b60edb04a087dc4189209b10bf84b9a618023fa9068d8336c70d217f10fb88236c2e360b1b0bed89ea270d30c010560836c440d3322904a04fea61802091b05ed89ea612820c9106244aea618020b1b0fbd825041d820ac1043c496a63dc6174306594a6a63fb60b3b1570831227d530e53076482274170a34e09d54c30642fca1fc09954c394c18660c630642820cc126609ed04d6822726153096d0419482a616860cf505328228c7c92176b058a833cc3f960d549e94c30041a620b310ff887ce41db6089b072d820c27c530e6d19d04b8a6105e0e2f06f3824bc48512a2984fc8fa826453091b0f8d8346c11360c5b1680490a61b9e08d70f9c85f3c5f920a2d0fe74bf2617c20e531e848f32457930a6d04194cf2656820c0891e4c3a7414a60c8305418348a4b930ab50fba8275253930e6304464c7262f8e) (ReplayFast.packedGroup 6 0x36ed121182a942e920a09066d83b6c1a36089b0fad87e9c158e3a430fb84a88e13f60bfb068d8226c12360edb187e4908e14a61f85063b839e419961f7318584bf0e1ca60db107428282419b60adb076d8346c2e36089b0fd38259c17f638c298e1c394c18120cdb056d83b6c1a36171b044d87e9c12ce0bfb05638830c1d0a38c385528ad0c128a3e209061c21dc6dda2b431d2187bdc6f060c7695a1c394c154a09450419825b44012177306b582bac11461793042187e8c1965364385258e90411453a43872982b24170a224399ac87c72788721951ac1821dc77060c09066d8346c17b60c4904e489c526f070a5319388f05277070e71182a8312417b60d1b066d8c7b26b070c011141839c44b3a3055062482f6c3fb60d1b044d8336c3e363c81050448a0e1ca60c09066d83b6c1a36089b05ed834ec3f4e0bfb062483914154a0985041982fb416a21f289e81c7e14772a0c769a81c7cc41b620877067c8e6b262072a7d10be8b3f42e5a206d047b833d415ee1f510fe88316c14b6095b068d85c6c1536091b05ed834ec1b760c7b07038261c1b8e1fa706b3838ec150e17fb07638dbf41892219506c8839b45b5a3ea89b7ec27241c8a0ded138a899647f4a0e9114684b3f649fa225d13be493f619123379182c8c3f618020c090504896741362094093bec300449c2089b0f8d83b6c18120a0912ce825042f620877067c8e97242fb09cd1b3e889744939367d86448cde460b23bbc953ec394c72ba0c8916de8273466f23bbd066d83b6c1a36089b0fd382fec6742280114de4eef618020c090504826c457da094096dec81b45e7a0877067c8e2f2537b0ac904b68b582437b0c010729828b4660a094104d8828245f0a0cdb15a0825b41a3616ed19ec4e2f61ac617930b7587dcc2e963c48979ec36c41d0a2195166e88f741ce237dd0552827ec1bf60bfb068d85c6c1136091b06dd831ec1c761fbb060382a1c1db60a090b96834b4452a1f23045182b0c10860b43057b839b45d5937dd8fc2831dc440a0e7905168bdb247bb0e5310ae85fc411360cdb056d824ec17f60c67068d85c6c154a097b04a2820cc1d72096d15d483b2259bb099d15ce85fc419b60adb068d85c6c1736097b06e387dec1d720879053c836f43fba2d5d8bca8226411a20ba09caec89746f39295d872d87f6c59b1215d860087c6c1db609410bd885fc274bb24e1044d83b6c63d9225d940087e9c14ce0d1b04cd8336c18760c4904e48c554139a2c349bcec9474493a339d1f4e4ae762ee2319c99cecba7449c2089b076d830244b3b0c770bb8823e4633b1ef707388fe527d3b269d174ec28b4472a1ef6934ec300449c2089b0f8d83b6c12820a090bd889c52493b0c0104ce8273449c2089b0f8d83b6c1a0e17c706048282457da094105e087f344f0a08f6928ec272418920bdb0bed87f6c10760c3b068d85c6c11360a9b04cd8336c120e08c707338236c14f61f1b0be385eec14ce35ed04e68302467da2bed8bb8890d267db0c0104a087f34670a08f69af6cabb410ee0cf914f6cdbb47dd931ed850487cc473593eed85298358c589136ed853189334435a17929576c865476da0c010604828241ce217b1063b82504188a1771073c8bdb63dee08cb13c88f05276db0c01051688a543e4608a3056182d0c15ee35f5052c8d9b41b0217b115824b9b613da17b29b36c3004128208d104ce8394c1c720a390fe282514113208330fee829b44b51206d94008feb63f4e0c6705338346c1136099b062d87c6c1876332c96d6c7cc41b6208771cd6c358c2f2617b910d6c5bac3ee6174a9756c3004495a0ec90bf885e443f220941052c83a84114208389256c3004133a0b4904d885cd41282081505de823441bb20a59071c4ccb618021fd104188254416a227a89296c7edc47ea177515e68a0043f4e0c67068d8226c18b60cdb0f8d8c0b42e5a08f7067a82bdc3fa20d511e644c0b618120a091fe6c30043fa20831045082b0412812bcd9ca682724148a234d19bc8c3342ee60b4b15668312449c20bdb044d8346c1db60c5b15ba4ab3650b21f3106d8821dc19f20d630bdc4933619f20a630442836e2619b0a53072582fac59020d530628830cc7f6a35610fe848d365cea177307258fed45fe22c809ca6c382414a62f8d04e685cb411ee08f5173a85dcc18160b0b072582fac1112268913788354c2e8a1f45051182eb46eb12f8d87048294c6d1a2e8d04448292449c2089b076d830241ce20d530bf587dcc19963fc1063b4ba367f620a529b46cc43410ee328d06d88a162651b24e1044d87c6c1db634550604831dc18920e71047c8211417b63185073c8346c160a0c6304658231c2ee60a9d06a18286c135a09329886c382419f20a630442836e41696174b0bb987dcc161608cb047585bac1112179307498292449c2089b076d830241ce233f50422839e267eb0bcd050948fd67c6a2cb5127a8e7d26beb0a850f748a20273eb0e0905298dbd418920a491a9a822226deb0bdb0fed8346c11360c5b066d87c6c56ea0845063b493d6148a3675062482f6c3fb60d1b044d8316c19b61f1b15bac30042fea08310fe8831441aa20bd904a08392c1582177305048b9d615d628749b3acfed42ee60aeb0bfa8a1d466f228591d9a87d2448eb095b196482a7250eb09cd0516896543ded3fb585298394c1c960beb164085f6418a20ac306a985fd418661fd1062d8256c1a360a9b0f838261c3f4e0ec70419827b412ea089d073682f52596b28010fd38319c14ce0d1b044d8266c18b61f1b061d89cd618923b35860085fd43fa2083106a88324412813535858587c2c2ee61ef306b58306c5cb13e3584e4832246faa09cd141a8a0043f4e0d1b066d8b0d618120b71121ac2f343ded38358fe6823da506b175106f685fd43fa238d9064e4df5662aa27151cea87c8c1ad6177306058392c4d121f45114a4e75618020e53056185d441bda17f50fe88c8a418b60e5b04ad8346c11360a9b070387c1c130e1fa706b383b6c1d8e097506ba8d154113a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1715043e8b3ac57d628090faa4f56e1d3a0a5d05d585dcc2f960aeb139c8e04c5fc608f913d54d96e1d3a241b0451835ac16d6176b0bb987dcc19e60b0b0445830ac2e560dab05d5825ac17d60cab05358386c3f961eeb12cd87d5453d62f9092cdc20041d3a0a53148d8355414ca0b6506b28275413020a5d0610828841c42289b1a4dc7ef41aa60c6305494a26e1c120a530fff825f475561fe306a98c82c11da0c63056287d14118a0933051482eb41111291b840083a7414a60a550490826042e821f411804829741a2a0e0d1a498354a6837178d07064906e16e608f30bb9833cc1ad624f904514bfae106637eb86f188e424fd717f517998327257d70b731575823ca47d7094305328355440d62cea92f5c346c1b223b4094f5c20046d923e890b8a8a0225dd70e9d0621828f46d561f549575c5dcc19e60d6b0ff5883aa59d717cb0fe585dcc19e60beb0bb5883ae6bb21f229fb5c200414860e65059183554116a0921041a82d0413012d6b96388842a6ad70e9d05298354c5fc6177305d58824c14ba179314288850274d70e9d05f587fac2ee60cf306b582bac3f562cb104514a1ae6b023de10604481ae1d3a0a53043e891c41aa927ab874e8294c63560a5d0bd587eac3ee60cf3067587fac142626aa98d5c3a7418860c3d1a2482a4a6d572471052949aae68620a929d55c20043e460d6b0bb982dcc125609810610832d271570e9d0faa8b4e42ea920ab857587bac2ee60cf305d582fac2ed6252b0f9148cae18020d5b065d8c10414e1252b874e8294c1d860d5310a0829727c572fcb062482f6c18760d1b04cd8231c14ce0a9d064e8f52c1ca5242b844d82aec7c71282b84ce88f2c1ca5202b87538b72c59c12fcb860087c6c1db60c090504835c45c8123cb86d182e8c3f252dcb86d385e9c1136099b05638376c193a0d2906044bb2e180224e1044d85d6c1db60abb0be38282414e20dc11265ce50410b138cb90208282251970b49066482824153a37a1076d4dd2e18021fd11fc28250414e208a10ff84f52e10da098d041983acc3f25394b871483122529717950be1839d242970b4915194f92e1ca63fad19308f02a4c970e53062d8256c1a360a9b05ed87e9c2ff6281306244e12e18021fd11fc28902240970d1b062d8ff325f170ded06a28af2411393b8b942c830242e923fcd07298256c6ac20a9b04598c64253170e531ba98bccc106609ed044e87db4128e0d47068d85c6c17b60a5b1a804d22e12360bdb12004e22e1802099d062d8396c1a36089b048d8371c15761f99042c837a413d21fdd0f8c825024a17087106968a162521709a506d28355242172fb30f914f82e1d3a0a53055183a8c1b260c7311844c82e18e6229504514f02e4bc60aa5165c85fec12a20a9b15994c02e17c61f929005c316c54822e7297f9c7e9c14ce0d1b04cd8316c118e0c3b14c04f7ce1d3a29f30bc982e4c12c6305094f9c3a742ffa0bfd052e4fbce1a360cbb1f1c4dbce3ea21fd1062d8346c130e1fa706b38a0046ee534f386a187d6416b208e91c508224241e70ce50fd6838d25ee708c7054e4ddce1ca6083304f6825143f8639d110a94f5ce5f6620090bb9835ac15d60d230bc98210c3f4622729739c394c12da08b312f18312254e709ed0fe1825d244e70b8515094f1ce3e6a0af49639c396c52ba247386c8820c270e70e0906ac87ee41d620e4904484bece1d3a0a5306a982fac3fd61773067982bac3f563a9505c9496ce1b5a09329cd9c37a43fb929b3854e8327410da34e09f59c5e4c435a0bb89b59c394c186608850531820cc2f2609ed057585bac113a17730fb9826b41c363b4904994bcce1d8e2933054d835445667095b0fe84ccce157624d3044d85d441cb61fd09299c2eac60a230329499c231c1d8e0d1b054d8256c3fa208310ba88fea254671f49123a820c244670cf913694f0ce3dd60cf3054583b2c6325383384ce8308c73a53033874e8267418460bab04b582974438217bd068a825f41c320d990fcc822f473a71fdd0f818371c1a360c269f69c30041d220d91103449b4e1d3a0a53064182a0c3e3e0c730ffe8358c7be124d3865d82aec1a36089b048d82f6c1cb627349ba9c7e9c18ce0a67068d8226c13360c5b0f8d830ec4aa71fd11d9a8940252a70a2d06968be6242a71f5107298de4c3fa20aed062d8256c1a360a9b04c387e9c1ace0ec706ba8a00410660c9d0526825142f653793872987d443fa20c5b068d8229c3f4e0d670f898a0041066094517364c64e1c120a530fff87fe412120b0905548e7e255270e090fff833b42f920c290be24d24e18c6088c9249c884c3fa1389387048372452e1309387638327241273e13074e4fc4e1d3a0beb0ff585dcc19e60aeb0fd585e4c4c260b929689c327452420bda9289c394c3f4e0d6719714c44e660a1eed1b244f84e175620090431829724c2709630409829725427096d06594c84e15da089c9109cdc8418013c13872982fec18ce2b6305524e04e1aa60a529409c20cc1a8a0aa49009c9f8c15d53fe39670827ea5fc72d6305294df8e16860d2293f1c5dcc40113be385f58b2243e4533e38b9e831e247c7099d055d85f1c4d9135e386a88fd224bc70e4505a882a945a8a1fd090f1c294c16161f0b0bb987bcc15d60c1b1e584cb8e2f6608329171c2f6c18760d1b04cd8231c14ce28e391ac8394a61c7296305f088974167233630bba87ce460c52b6386c2820ca66c71f3912968ba7478852d6386b582bac11460a330bc94a58e1912206304528a0043f4e0c67068d8226c19b61f1b12318f18e18021ee10bb08250248c730fd068e82ce460c7310312964818e3e7227a29fd1c5dcc1a860d6b045149e8e5b461fb7069c82f844a5923a386338f68e615233a096d1cb28c17c231a31d9182ce4638531a3851687bdc7a0635030bf883b6c11360bfb055283a1453da08769651c39c44b3a0be114514e28e15920aa49451cdc8c7e460b39174e4fc8e2eea0b3918814dc8e54462b231d91c5dd459f92b23859c8bf0c10ee) (ReplayFast.packedGroup 6 0xc49048687bb411993ecf8600827ec1bf60bfb068d85c6c1136091b05ed85c9c1db60da70504830243f2637d704a0835c418920db11da7c2ec417c52b4f998788c3c65ae20f717bb8813c609e28010fd38319c14ce0d1b044d8266c19b61f1b061d82824181224d712274b13e68aa0db106244913e74ee31f70ff187f3a609f1fff11bb4813e1d3a0a5318fb87ef414fa1fe30f918b3ac1aa60d6b05b585dac2ee61f73067982c2c11160c2b0b95836ac1756096b0655829ac1c361eeb104785cb4145a0d1f058b8350c6cb5208f8fff8325c14be0e2d0b8f85d547692259a9987cf43c461f3a7704974f43e61ee32f70fff8cb5c43ee0c97074e8294c3ffe31f70fde829f43fc61f2316758297c1aa60d6b05b585dac1c5a17730fb9833cc2e3e0b0b0445830ac2e560dab05d5825ac19560a6b070d87bac2eaa0d4312cd4c7de6aee0e9c90fbc3a7414a6172d051687cb47c6e38f7068f4cbde1d3a0a530fff85d7c145a0c5f1c7bc7f8c506e0d52987bcfddc41ef3a7704174fdde76ee2f779d3b829da6eef08331f7987e9a76ef1fff06498f5dc46ef3a7706174f5de1d3a2a771abbc29741756177306b58c5de7fe208a290bbca39c179d3e7784b6837d467413677854287ba410f13a77847c8ba5a54ef0e9d0bde87ef43e460d6b05b585dcc3ee6094b0ba58204c5f6d3fb78ff4825025f6f0cb91f1b8267414a61fe306a9830cc179e37371cdb8ecdc181139b7955b87f3c180224d70bb887f6c1282089b1d5bc370447c52ab787298246c3e360d1b044d8231c3fb60c67041987f3c2dda0b7118bc87c726e6f099d05048ecde19b609db068d82a6c1b8e0ebb0fee82c0c10b21f690bf489334109d3e37842a8a39a5c6f089b0f8d8ff324c6f0e5305fd82b1c18ce0aa51fd087c72586f0c5b1c458346c1b8e3940941bc29747f460baa901bc282449ae0c0897ebc280c10a537d78fd885ec417c53bd78450835c418920b4904e84f75e133a0cdb06ed8346c13360dc70bd38ac5a43af099d048d83a6c1a36099b075387f1c562d32d7874e85bcc57d61ef30fde8c6e249af0c010bb88fe5a51af0e530504830243f6209b10624824a41a520aa50f8e88d5e11661f6c9eabc3a7417d61feb0bb9833cc1ad61fab1d4a87c8a7caf0a0d1ec04b95e1b4e371706018214a74af0c010fd38319c14ce0d1b044d8266c19b61f1b061d8282418123f9784a082dc413620c4893cbc30041d4e0ba70bd38346c1536099b048d8371c1d760ddb04a08932c1b820a08974bc204c6b0d3697848d87c6c1a36089b066d87f6c14120c0905d882dc41891389784008382414620931100b4fc5e3fc63586978bc5dc41281371784ce85f1c1b4e2b178fee8214c2e7a1f929e8bc346c1b8d2d17854a825026a2f0aed1f0b4945e502e0a529c8bc2b3418120847108bc346c19b53e17968982bb46792177105b8886f41891321784ce8932c72820dbd06294d05e15da27ea920bcbfcc5e6628e2940bc38cc14661f0c900bc294c4fce35e711738b5aa4fcf0e9d0451835ac2ee60bab052e8db9c6bcf08f90fab4979e1c8608a305b587dcc19560d6514e44bb9e6b0e36e7874e8294c1b3a2d6b190588b9e14660e330bc985bac3ee60cab0f864a39e1d3a3d670637831cc46ce358706ce88d9c56cf2d6b06a18c82a46cf08f907674f59e10020e09074e8ab1c14220e11067387f9c1d2e09970fcb8280412020c731713836744f4e08a305b585dac3ee60cf3052587bac6f4e08c50fac4de9e40a22d6a93d3c294c414e32a716b5830cc12860a3317f18245c2f261773060687bac17560beb067985dac4f8236f30f734ca9e118a16f9057c833e41cc20df30fb98362c149620269053c3a7473b637db167587c8c3eaa17550bb58299414fa0cf3048b85fd43dd63753179982e4c4d8e28e29713c3a746f8e3fc7052e82eac2ee6098b0625835ac3e463b47046282be419f220278b74835627f8f2eeb06b28fa226f8f3dc7045185dac19e60bf317638d61a7b8f0e43074e829741756177304f9835ac3e463b471763c5be415f20e609363c23e419f229529563c961c3fde0c731ca38ad1c748e0e43074e829741756177306b587c8c1b9e08f91da3cbf8c5f652b479fed83a7411463e8906b585dcc17562f909ca3c3a741b3a2e4717ed8906c53d52e479d238373c11f2343a9d23c906c11460d6b05b585dac2ee61f73067982c2c11160c2b0b95836ac1756096b05f5832ac14d60e1b0fe587bac4b352d8784a18354a6b0f3a6b1ab54961e1d3a0a5310bd8220c19060a8307418260c141e0bdf05ce82c8c18e60d6b05b585dac2ee61f73067982dcc18160b8b07258252c11960bcb052585e2c3f961eeb111985d3c117235fb0faa85d547bf608010bfa8801c700e2207069085c843fb122078400826044de20cc1194083462700f08f91e0a8211447f5200785c78dbcc130a3c0b0fc2828bc11f23c1511fdc82843e293dfb840082454501135fb84008841455f636fb04908260416821f410bac4dbee10020d5504608eaaa55f717f5179989dec171e36f30fa887f4418b60d1b051782f6c782a2e7319098397a4ef708011abd83554118209810610838843fb1357b8400824843e2a26f11e0a8346242f70801074e831cc6cb63fdb1ff882fac2fd61feb040d85dcc3ee60cf3057987fcc13160c4b0be5822ac1ad60aeb0755823cc3e561fab042587c8c420a3cbb052e8e9ac147a0c3d047c83554152609211a0d82604635617411f4a4f2ee10020e9d05298394c1b3a2c3b043e87ef41aaa0b9305498230411f20a330b86826042dd223eb0410828847076084d0f888224414920a770bfa820c45c520cd3056982d4c52a63560961dc33e468770d4316b5490ee5e660a9c9c1dcbecc651208c5062c835627fb72eeb17edce76c75b537db874e8294c10fa1fbd0baa8354c10560a330579827ac152539db85f587fac2ee60cf30be5835ac3f5638ab0f914eb6e1d3a0a531fad85d542f96082b167585dcc15e60bab04f58d26c14b93f5b840083a747ab6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa090fa487c743f9a08950b8f5e9863f9a171ead30c30041ca67ea1068d8336c13f60c09055285dc417664ba104a05d1861802099d072997104f8826a413a5092a84b3426da105a98244c10a61f930b9e87f747d9e177d055282ecc974209410bb88e45a97430b1b064d8da5c2e360a9b062385e1c5fb16da184ce989048d4208530fc985cf45fae1fdcacd0c30041d4e17a7068d8266c12360ddb15c05fa861802091b05c38211c1282090d0bb8833328d43099d06898f3fcef821fdca550c371c2f8e1fc7068d8226c13360cdb0fed83a6c406d74a18600826743ffe0a5f20e098904f0420e5d2e9083a9c134e0ba70bd38346c2e360a9b04cd8246c180e0b0706ed8250414120c0904d082ec41b9a171f06018effaba43099d0fff95104d8820dcd0b8f8300c10a608fd057e85bf49c420adb04ed85c6c15360c0705838effa9c430c0106049d60411424421119f91604197609bb054d8346c13361f470f838261c2e0e081d056a85bd417aa0b74a210cc7641b8d782184ce87ffccf8277c10fee82f1c2e360ca704498373410a617030b8f5df062ec671810fc959f061802099d0fff83a9c134e0ba71e7f8346c2e360a9b1eeb8875c1b8e096705838302412821fdd1e68826842ec60cb306e682cf419aa171ea0e0c3004133a0e530fff82d4cc1820ea706d382e9c2f4e0d1b044d82a6c1336091b06e382fec1d760ddb04a082a9418120ea104d0826cc1b660dcd0b8f8bdfc3fba09030fcc58306ac820c0104ce8394c3ffe7e410504830241b620bb106e685c7cca82090304298314c136609bd05529d60417f609a1044d8341c19a9654184ce8394c3fba0dc7068d827ec164e0aa505f1826cc3f257e41872983b6c7bae089b04d98f582ac831fff07098214c18060dcd0b8f5a9063e9228bea520c3004128227973c40589068f024040a120d7204427d7c4184d88a2fab88317f53d405b1063ec60ae320205d1061bea0c9eaa20ca6841339644184a087c745242091aac20c246c1d360d1b04cd832ec1d4e5080a020c394c66fe083305d887e9c422e0a08abc0c25b46fb167818fb28e6ba8f030e5306d88282419b60adb068d85c6c12f61fa70fbd83ae4106608e3053c5d60618020941150487dc28b030c01064d83aec12821f190fcc5c60679fe3c2106598d0e41cce0967068d85c6c17b608a7056d8cbfc14117a819f1782a947a5e0a090fa48ce8411364281855d85f1c4ffd5c81b04082a94990309fb05fd8346c11360dc71bff5e20612360e9b068d8266c197650818fe388cfac1030c01145f826c41b621f4905d882d24fa020dc70fe38346c13360c5b066d83a6caa015301872982ecc1b660d74be80c394c7efe0b5311ff918048a01550184a08dc4413a145019ca08214c1d4e0ba70bd38346c1536099b048d87d6c17b60ebb06ed8302449ae302f0fcc518061802099d0689823f498020941048d82c6c1a36171b066d8236c765d4c019bff8226c17760e7b0f7d98004181209db06ed82a6c13362b3eb000c300411422b2f04ac829626fff0abb13ffc369c467d3bff856a833542dea0c1491ffc26743fba176315df8f3fc78420cb31a1c8399c12ce0d1b0b8d82f6c114e0adb197fc302449ae08929e7fc30041d4e17a7068d8266c123608a706ed892fa7eff3e7f19bf4bdfe1806085304fe83a9c1a36082699bfc26741ca6083318df87e9c18ce0e5d068d8226c164e30c49f3fc3004133a0e5304d98aefc1cba3c2f044d8396c13a237bf0604822841282091b068d82c9c1d4e300a9bdfc376c527e099b0bd34aefe180237171eeb8875c11360c0904a08396c114209d098dfc30041ca608330fd38219c18ce0d1b0b8d8226c19b60ca70f8d8dc5c497f0c09178b8224a517f0a09185fc336c13b60ddb068d82a6c13360dc7159fc3aec2f4e233f84ce8e504642e08530fcc85bf43fb9293f8729826cc4041213f8fff8d67c14120cdb076d8346c1136091b0fd38396c17f60aa50fc2880fc11f23b350617480fe10020e9d0fff8877c14d20e6904b4835a411ce0a57073b85fdc101e090f058085e7461c521df8fff8f57c2dbe09df0b9b85ebc13de0b39166f8f37e2eea3b9e966fc3a741ca62d5f17af820cc18662d6b06ce8d61a5ebf1fff04a28d61c185e0d8f0409824645c093d5f8bfa8f4ba5abf1fff0b6f8277c2e6e17af04f782ce47f3e0aeb0f7585dcc19e60bab0bb58228c3e460e43072987ffc5ad621c106198c9841b1d3f9f8bc982e4c12c627ce93cfc5b9412813b9f841887f441aa23fa891cfc7ffc19ea247306cf4d67e1c120e9d0fff87cc413620db105a4896bc2dbe09df064b85cdc2fee17af04f782d3c19f20d630bc982bac2dd61eeb0bb987dcc19e60b73058587e2c129608cb0615824ac17560beb04058292c2e960cab04d583b2c1656176b04448f5bc2eea336f052e82ce463de1705070483a7414a61fff05dc8e24c19720c45040985f142ef20bc90be4839f418fa25c906918b61c15e931ef8400830043ffe0cf504188316c1cb60d1b044d8246c1db609410604830bc10420e7106228204c13021779048c831642e0a08e91c394cdbe2e0a0ce90fdc4f5be3ffe216f059c8228c4e12214105218bce242df0b39161d8228a5cdf0d630bc98de4411193a6f87048294c2ff2080506278358c7d65346f84a78247c12c60a4319844c1be51ce091f114a8cb825f5f099d07298235415aa24af0f9e8305414b20e5904a28bfaa4b5f17f510a54e6be1a7a1fb9073582bcc3e953eaf9549831325d5f0e5305ed830ec1a36099b04638299c193a0a9d04f68cd82495f099d046a82b543e7a1fdd1890835f4565d372f85818bd224e5f08f910bb4ecbe3ee20c089597c30041d420a3905a24f4be1ca60cdb076d8ad041a36089b05d987e9c7b453e2f85fd87fec1136099b076d8271c7195322f8ba482b245f093c2f876d87c9c1b4e0a091da787e4a505f0b6312d94c0be18020ea10fb84ff3e12360bdb1a2a831224f9f09f91eab8ad3c74ee0e2e91e7c302419b60d1b05ed82e1c108e) (ReplayFast.packedGroup 6 0xc9d3ba4c39b414da2ba1062451d266f2229c8bda4c350c3eb15b498fee837945a2d4b4985298254c1d2e08b711e48b0e452615d4986008e3e416c216e104a055526133a5149172b8314c15aa0ed5057e826f43fb951499cdc82672c2930e9d05c985e4c3fc620b0b724cfedc3fb94e4984ce82fa42fd245810fee51926405624e1044d87c6c1db60a091f1599124b89234551765571265d5e0c48b624d05c4d092177532b889382c8930aa510628ff8af0930c49102582f6ad0930c7306869fe22e0930b6f0be6833bac0930e8b04e58c64aff130801074e8294caee24189042e8317415460ea304d185e5c193e6f61054982bac2dd609eb0bb987dcc15e60b730655820ac8e121f9f0532822341aaa1f55049085d0413014189840083a74c3e252890534839a412d20d690473839dc101e0b010bce8e0d461c55289859c9b222c5130a530bc98f7cc14c63c88b644c20041d3a0a5321f893424fba2670904d28369417de0b6f06aa88a542f96082b045185dcc15e60beb04f58b0c2ce1373092384c303449c2286b142c8d6445c6d73099eb387c7c123e229518378228cda13094316b553426171a46111a8b8200418020e9d3ef88346c19b6094704638282418121f3105b885dc418921fdb044d87c6c128217b1210482694174a0b6f072787f345cdd4209b8049dd843f9a094f06b187bd4ab62091f0619983842e0a0b43067499e02e0133e3704a787c7c7f3e0aeb0b7587bac2ee61f73067985cac1956176b0f7a838343e4608a31a378945c5f6543f1a7b0937c2fbe30bdb069d9cbc418914df18bfa8938450d62859044d87cc43e360edb1d378ff3457e23fceb0f8c331419f208f910ca82b3c139e48f1044d87f6c167624e106249cbc4fba22176b978c267416e21eed060488f3c19b60d1b05c38211c114e090d0fa682bf41d6a28210b89523c618021f1b076d828241812272f3ee885dc4128217b1042755dc610020e09064082a04146209310b84822dc136e1fd70fe6935c4198a25e7100b535c616722ee6bab8c28347cae6571942c8a1ac11361f1b076d8ff3477160c5b10628b38282e30df512708226c3e360edb05038341c2f8e0aa7050483024a4e2447121d85c9c6179a2294a938c30043f622fcb04a08312413420bdb046a8346c1d1a2f72a238c30046a2e22e30624834a412520d71106283274128208c7066382b0417823d91068d85c6c528a08d50f8982a1c1a6a345106da8944a87630c011d5b976c61802099d04a082684c9a155b1872987db4448545b184a1824caf36323570729566c619120a490639906c2e363099d059e83af410b141b1872992f442e920ac9074282e1411920a09066d82b6c1db609db068d85c6c11360a9b048d82e1c108e0dc70fd38366c1cb60ac70583820ccd4620b391e6f9fcc496621fff399885ebafe631fff04ef8233c645e3a430ffa8357c3f3e0b43067c82f347c154b31a9989ccc61bea322ea998c7ffc2dbe17370bfb827bc169e0e9d067c944c47f3e35870f758367419e62d6b0bb58d962a2634b510bf68225481220c0104ce85d343e9a0b130bb887f74d2220940ad18c203410616a318fff910c4748616df04ef85fdc2f5e09ef05a785c7c16724fd10fe695f4288631fff2de885b7c13be17f70bd7827bc14be0b4f0b8f82ce4efa24fd18bba88e7aefa30dcd2be8c3a7419f2358706ce8ad9ab7a309ed0f8e5af4619f23f9ea5e8d0904e8c2535125a893744fba36dd10fe68347adba317cd1d2253746e3a21f4905048336c1db60d1b044d87e9c17f64ed0b8e8c37d47c5e0a9d05528231c1a361fa73b6853b46154a76d186009ad4414120c0904d8836c43e920bb13ac0826841142099d2c68837d46742089b05038341cc9a30ad5046a87cf4182958d18ffa8ce84153a089b04638331c140e0d070be387c9c1a36171b06dd831ec15f6098704b38bebad6a30df51e9752d463ffe0bcd052f54d463ffe4aa123089d6442ee25851055291544aca240513d3051546fca209b1050483b6c11360ac72fc88394cf1225790bf28c394caec273e10419825b4f7c156518729826c414120cdb076d8346c11360afb05c38211c1cb6445105a2826cc17665791068682434c0a14451864887d4413a1585185fd91d84113609b1076d82822c0a308950ba650146aec2721139f057e461bea21bcb7c8c294c1aa632891df155e469722576104d8828247abe1fff3d3052e461ca61fff04199cf8413620a09076d8226c158e49e0bac8c394c18120cdb056d83b6c13b60d1b0b8d8226c15360dbb063d82bec170e084704538366c1c761fbb0fc38259c17f60ac7075d82c1c154a68912248962441ca60b5305d9898dc119a0c6d0486512461ca6789184d996246af020832b448c7ffcf4c27f11044a8333481230d0d04865fc461ca609b304199c84413625e110486984441d921733044a83004133a1f4d348887f7416fa08fd0b7e82d1419aa0ad50be0826d41bb20a59051c5a446133a0de50fe0822f419a96111860083b0444a21712af08c267416da71e104f287f741d2a4be0a308c7e9c74ae0d1b0bb89284619b60c08b908c3004e0220c09066d8346c12360b9b057d8229c1282099505a28267411a217130b7e82e82e0230c010bb88250412360b1b068d85c6c197616fb065382d14a1c21712bdf0c30042ee20d4d322052f8616fa0cd4b9f0c30041ca67ee106048336c1db60d1b044d8246c3f4e0ac704a0820cc3ffe61e124f0d5e04f4c171e19e6885b8c1b1961e184ca83434fd417ee18600826741ca61fff0bb88250474ae091b058d820cc1a36171b066d832ec118e0e670b7d82824168a1f491bec87f342e3e50e10fee82c0c10b20ebd06de832caa1c317191fc058386fec2201307495fd8614a63d5706a95bd863f9a0c9ea7b0c7f34115d77618fe687c7aaec30e5304d99ad828ec30c0104fd8be0417f56b6186008394cf2c20c09066d83b6c1a36089b048d8211c17f60941055282ecc6d117961860087ffc2ee20941048d8da5c1a365a61066d8231c129a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f550be585dcc17d635d9059c82d0c6d915579b73c839dcbcf1457984ce87ba444a208590fee85cf4e651517986008267490b2645904a0579e616723a38b73cc7ffca4f217370bd79ea62ccf376a9048d87c6c1a36089b046387f6cd551527987048294c153259d905fc87fe4100a0c050bf38335c1dae0d77059782ebc10de0e6f0584821a43e720b39261c986e418e617f528dc827e417c246291400951a41a5a0a2d1b9c976e419f208f917cc576e61d3a17cb0fe5820ac2ee60cf3057982eac2ed609eb052e8a9c43e4551b987328c622c373097306fc9ee6444260ae1048d87c6c19360e9b2a8c8346c11360a9b04cd8201c118e1fdb05dd8221c18ce0b7b0bc387f1c14ca1fe505ea8243472821f55061f85cfc2f9609ff0bb985bfc18560dab047f82dfc12fe1f35072987ffc1baa0ced0bfa9aaa4147e0e3f063f87efc177e09bf2e1c87f7c117e0cbf055f83afc107e0dbf055c85efc10fe0a7f073f835fc127e177f0fbf833fc15fe1eff059f837fc13da0c1d05ff820cc1a7e17ff047182c343e7d5c39872c9176414b14c39874e831cc9fb224310b7c82dcc2de617730f79835ac15d60c6b045187c8c17260a431d4a53f66cfb208f9056755f6657b22800b3ecc3a74abb21773046582eacc0920af30fb58228c3e460a43052e87ef418fa097905675576619160acb18c9517662fea1f51294c5676610020e09386c830c4146209310fb38395c15ae0dd7069b832dc1b6e0e010680823c43f5209f9074e928a4145a0c7333cc838dc14ca1f5506aa839841a2a09f306f985dcc3ee60bab065595e62e1b37a99040090e641b8a35d92df482fac2fd61feb040d890c42ee61f73067982bcc2f960e2b06b5834ac3f560a2b2cac8375416860a65041a8355416820921274c5656610020e9d1fb5829741c2a0ec306aa82c8c12ca1fd5274c83084c7515659862d8396c1a36089b05ed83b6c9b514a59869685c74118e0ac707639f1661a36089b054d8246c1db6095b181659166163209513d9487e641afa0938a42cc27a415220dd8a82cc2fa4510160598600820c43fa20e51045083124169217f0abccca72414b96799a9f483314abd17b9984b987cb4b9524c813f1496104be327218a1ccc299416720b432df494fa411460d5506b582dac2ee61f730b9582eac17d60cab05358a46a83333989053a5fa66180260a904ce5ba6614866d08a74cc20041cc23b7904c059a6613d20a91066c5ea6616724518ad4cc34b49b516a9993a48316a953328012d0c8319aa533091b058d87c6c1a36171b044d8316c1b0e1fdb044385f4417aa0991153998ca291330ac735545c26614ca42190faa582661ca60a05070282a92be330e53065682ab4112e0bf70f778237c15be1f1d046382b1c1a36089b048d8884c85017d1984e88a98485016d1985f09dba29a330be1185f82022aa331f1b15ec97fa28a330801074e96fa4f43235d905f587fac2ee60cf30be587eac3eaa175507328259414ba171504c05e866a7d247e8ad0cc226c8c524a198f8d8884ae433089b05a382b1c903142198400838242f96082b0bb982bcc16e60b0b0485833c415e222b918b85206618023c633df4966c4181228d73ce457fa612360e9b068d8266c1d4e1fc725f451fa614ca1f54bdf4c7cb4617d5be9920d8250c70e14be984968e504855153e9852985f2c3f967de98bb9833cc17d6176b16c38228aabd317cb0fe5820ac2ee60cf3057982fac2ed609eb05c99c8a41d3a0a530fde8b61c124576e9acd89b122add30801070487ffc2e021f0104408304414220e110f8485d9c19ce0be70ff387c5c192e09970fcb82ce410d20be10639969a4ccd209cd3fb485cb4142d7f6984fc956a47c6e17f53db4835ac2ee67da910045eda611461f23042182b0cfad21ee70721886e443817d6984ce87d443fa20c5b052d8b0dc1a36171b06dd831ec1b8e096705a182964122e0e39051c87f142e323e4b0fee85d8c67e16669b2348215413f25c68ad34c5ce43dce7da9100485dccdf220d6b07218228ab8d31f390649918a450025469acd89a122c8d37869050b511a6af52099cbc34c2674d7527ba90b928229450021fa706338346c1136090711f18b624af535829058182ef41da97ba98f9c827e4eb516ba984b9837e43e722d893cd458ea61d860e15065a5f6a6190a7b4906a18d90a9b537a2905045d6a6b3624170aad4d18a4500165a9844d87c6ced5179a9aea48bbe4b9923580a4d4c300418ce3fad044d85b8416c23808af54db72419396ea9868d8321c1a6976a986008258419c20940a354c228c3e460e4310e05aaa62fea4aa9864e827b41bda62a9bf94831228553085326548314ab9531f1b1e3190a029953099d07298338c3ec61fdd0709820cab1533e79110988e04850170a9850685dbaa1530dc104a0582a61632171937245fca647460e52af94c852c50b16f29861182aec144e24d8ab94d184450016729874d8fe643fb97b2984ce82aec2f8e39b306cc5cca61af608fb118058ca678260e4506245f4a6589e0a08ae94c37b42ea233c915a0835c414120c010bfa832746c920ec704a082a6c1582095b06e85f8a617b61fdb068d8226c19760ea73514598a6630a0c48a314c5fd46ea57a2997e582ec418916a298be388cfa94530b3929145c8a641261792a914c3a7498521fb31c4b836746bce3586a614d50a418e63896aa14c20f48f920c731af38bb9ab0530c0104ce87c6c15760d070be387f745c8a0e03056a836543dfa09410be085e628f93177526e487f5c10220c732ee48226c1a0e35e73a6490b22bb931f391f2b5b726ee920e52a6e4d272419ea0c3732e4c7ce4b3624708bce4c31241ae20940b4e4c3654128149c98600833d4186e0ce104b088b8c12821f1b16f08226c7c520c48b364c7ffc19da1f8cbd64c7f8c1a2a084cb564c350c452a0d22b964c30043ec209e104a050b261cc647490bc957326113617c706d395522e993099d063287d945c8a0c370fee9a3261ca60dc70be38346c113608c70fed8319c6742) (ReplayFast.packedGroup 6 0x6c558600825043f2a3f65060e831d288ab17d1062d8296c1a36171b04c382a1c14ea0c1d049a5fe561b760c7b2c0a5be5679a217430b9a5de561cda17491f5459e563e0e0887068d8226c18b61f1b12495ce563e720df92c548e5042f8e1fc7044d8266c7b020e9b110959656114a2801354c85f42b32b0da1056a5a65618663d7306245c656102a0abd059a5865612520c48a0cac364444c17e9586a8825d2bd2b22132c4a5ba561d5e4e95867a9ede2ed2b0b91066155a56153a3d09046383b1c1a360a9b05ed8256ca52b1fd104188394451617c9586339725611364a18b64ac39b414da0c4904198391473a2215118f85625610621fd1244ac35447da57095b78a833d4e132527905e28271496916f1585cf9745410020e0905e28d76417d61feb060d85dcc19e61ef30505823cc3e163ab0ae8ad3054186e0917059c820041c1266150bc982bac1bd634890bb987bcc196208b105b982c2c1a16098104448a4c477b1661584008382418c60e6317d98aec479e23f091f188cac47ee17c15847a9dd1411ea20aaa60ac5f5419ea56e9293c59056afb21f1aa20ac7f84195d78158ff0833dab02b0a59041c5a05619b60a08a40ac2bac2dd617730fb982fac1c3638130531822148b6177e584369fde2afcb0c013872826728fcb0d630bc982bac2dd617730fb982fac1c361fff0f9c94394146e16f7068b8367c11de085f04cf83abc2f3e086905f08dd4c5e6628011b5988022bdcb0c0104ce82a3c3ea236f30fe8830cc18b60a5b068d85c6c12360bdb0f838261c1b8e0967173982f54113a0ded06248f5cc107a1fdd14a58d214128170e58bb48a8a2a1cb0a530b8282d0c505e0d52afb2c7ffcfba20bcd04fb82bbc126e1717052f8257c18be0b5f06d787ea4faca72c93ad25f5963e36089b06338a00487f17565861d88b8c13360a6714005e5963ffe4e6530b29f744179a0df5052f58596ee8a70a50bfa87ffc13ea0d9ea732c7ffcccca5645052f59996ef4a17a1043493e94ee8a0aeb0f75827ace14a1773067982bcc1756176b041587c8c114638ab0bf0820dc1c2e176f067b8247c195e0b1f044f82a7cc00a76a8a7d2c5f84fba177a5a3d29ee94ac8a0936a3d2d59142e2d7ba5b4d28c854ee8a7dd105e6827dc15de095f062f82d7c1b5e1fa93ad2c7ce4914955a58b928a00450b20c09102587e9ad34b71a52b2282bbae34b61a52b22827dac34b5aa5375282f342e720e8eb752ddd1415d61eeb0bb9833cc17d6176b18bb56a9610d27ca4b552c394c3fb60ac71ba0832b4155a0b1cbe52c394cd14a0e050682836bc3e1e72710f9182b0cb14b1f5114725a296ec8a40a4a452c27e4ed0970a5852982bacfbd21eeaa052dbc949e4a564504af5bc96ac8a0c5ea792cf60411361f1b068399494fba277450f75833cc2ed608a323148a004482e6e9905478feb4500209f92a3459496e24a4925140092094ac8a0e9ea492d26a4c24971258bea956a482496125ab2283a3a824b78f917f98f6043df2089b0bad83b6c18020e533b7c89fac1bda09ed0419825b418920bdb068d85e6c18b6374b0fe8820c4c84b087504288270411a958258631832144b6548258bea93f143e720e5305028381413f22361247c53f1616721f3923a2821bc2fbe6bc5047c838bad78b1f3904ce8394c8e8a088306c182e0c2f061f8305e98303c2fde086904fc831cca98a178f190a99b1412361f1b068d8226c18b60cdb0fed820c4c0b23ed2b362dab14848a095f05e69dd12d58b0c01066d83b6c1a36089b05ed8396c10621fd106c883a44480154c596398226c3e360edb2e2295112d18b0c010f8d82aec1a0e1f99056a83b541b42279eb7a2c7f449e8b0aa104a05dd162f260c6307318b5aa8e8b0e5336a2832b4155a43452a8285c742e4a7284a1a2c3294164a7285058e5b516aa8a0b2521828dd02aa8b414504ce595163f5209f906045e51619b609db068d82a6c12360dc7058395fe2828b528520428226c1c060b0318e45d91616be5645b93882f34930a08a2bd22c5f6c150e0c49073682d2416695245864e834a46489424586049461414115c45860482824a30a727104af5511611466585066d82b6c1db60d1b0b8d8226c17b60c7b04bd82a1c158e5b85054e832741cda0c490b9482ca41c715b85860082894124a0e39061c8328412820eb90b72834d457521f4f06b195a12cb0b0c0905049461412be0bcd24c2cfc5c732a0b92a8c2c30042ee224d704a082f6c2dca0ac137545da16b80a75a8ab42c228c1a860e4330705ea1611360ac706338a00451c57285ac7c82b1aa50b0c67318258a161802099d048382c1c2e0e0d1b054d8266c12360dc704ed826ec12820c0907508dcbc3f316085b39482502810b780530028a0043f4e0c67068d8226c120e17c73dfc5ec1611aa090706838346c11361fa73182ca004c3f1430585ed950143fb55d05872982ddc17ee170f1bbb554161ca60cad055682fdc11be0adf04cf87c743fea08c705638346c1136091b06e395812ec0b082306ba558161a0e57f8b302c261c1b0e0d1b0b8d8231c10ce28e2b902c2a741cda202ab102c870418b142058ffe943e2f80b17252e02c229450021fa70633950161a36089b0483923e2f00b1ff53464987e4c00a089b06839efe2c00b1f1b1b248226c3fb60c6736e48ce82eff31ef93e9455fe6133a70f91b979efe61802099d076a82b5415ca16e531fcda7243fb943f98f8d8d92411360ded0fed9fde47cee0c48b2fcdcb243e363649044d827b41bda5f78b8fcc226c3e3670f8b0fcc7f6c158e0c672f548ce82ddf30be10f9c95be2edf317f5121d55be6180264f905b7953e4b9527be926409f8a411360c0905048396c168e0ac7146b8ef5c948154f98ffe9e3e2c9f30a0d2f949d5c2f1f375a92a34563e6113668f98683923e688d223e2b87cd83e4180150f98b9682dbac1f308e106f082502fef323d9072957de63fb662a8b7bcdfca449c14f79868d8226c17b60edb2d4c51de63fb64898bdbcc20041d3a557904d2836941a5e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9906fc87c0adddb1f39393653bb611e2430cbb76c7e9410ca081f070f913b2f5db0ea706d38346c1136091b05639daa4e40942edb0029d594432276a906c8974a4189154ed841888b24ad2944eda0ca9d594cc0a0c490ba8837b414e950ed8649831cceed940ed846383b1c1a360a9b04ad9a952eedb436d05bb87cbc96d9476db04c827ec17f67c590bfd52db618021f3905f0827e4d969436d8600826741ca66e6d04ee837741b060b830bc1825743eba7e6d0696828b43e720be104fc99032fcdb1f3905f09c9b2dcdb1f392a969b1b41c3e41951ac888b8c18920be11170529b6ed52726dbb7c962544fd60e6d062d837b459c16c6da3d682f841802099d06118d60411361f1b076d82aec144e241706ae823743e0609f932a287e6410b20a0933d6c3a84a15147ad8b8795f92f75b08010731835941c860d3d05aa82ba47e7143adbb54938d2fb5b41ad2ad687c5c163e6ead04cf556b6d35a0caf044f87cb4145a4eacb4d6d0c34b45a6e95274a85e7cda5941ad8bb3820dc146e6eada18693a529d5b6d2d054f833dc2ede0d1f048f831cce4e24d35057585bac2ee61f7305d5829ac3e720be11999918a413f240ad041e8290c3eca30090fb493f5470660858a056d3cb43ea20c8f10e08df8a9e5b1fd133ca8316c14b60bd5068d85c6c17b6098704b392c3412ea0ac306918250c40116d2da18687ce418e6552dbbe69bf34b45a7c5504778217c3e5a0a2d074f934d415d6177305f582f8413f22f331999918a4abaa703523aa568b6add20cf5048b528b618020e5306118a62c64520b5304a0835443fa20c5b068d82e6c17b61f0704c38349c18920bd506f6835c412ea3ad13b2a8fe92df9b0ce73e2a85bdaef9b0c0104ce90f342ed2175d056e87cb417c209f9257a54f36133a7195049a50f361d3a099d07298308cba9a0bdd0fcb836dc1aba08dd0ba987cb41a5a0a2d05f0827e416be2ac72c4a8ccccaeaa0c5b052d8396c15d616eb04f58346c2e36089b0bb987dcc15e6091b07038261c150e092705139bca41756096b05f5829ac10561f03070c821643ed2674d068a8315414ba300906218e04ace9b0b5506b2945d2f69b0e9d06a082d94102a0b550b9a8345410863009052e575361802099d0f96828b4b89a17a50fd28219416ba0cdd057782f8413f24d3528da82bac2dd617510bb987dcc17d60a4b3526820c484aa28d8b526c308c1b220c4905ed8346c184e1f03176c571361802099d07299b234b12a2f3323148316c14b6095b068d85c6c1536091b05cd82f6c1b760afb07038261c1b8e0d6706cd838ec3f760cfb05438259c2ff659553f46822748a6a09ed06f687f7410660c4905c283644de1a16f105f8826c4154a094116ae82d12fd1b099d07298307414da0e6d22aa820cc18920e5906a28c7c473a23fa504f885bc43fba0e912d8682a92d91b76a906f887bc412361f1b068d8226c18b60a3b046387f6c18ce770d0ba88334418926f0d87369de541d91770d872985f441b220c4917c58a6a2b61b2a511d5485e12961b0e5304f6837b4d32a0832a186c20041c1217a1308687c2414020901051682c5c18e64d3504f582bcc2fe60a990730584363e5a7d55063983004133a0e5323fa987d413ba0ddd06c182e0c2f060bd30be983adc12ba1f5d0696828b43e724c1504fc85e7cc81b5895062d8296c1cb60d1b0b8d8226c12360e0704c38301cde526c5506c0835441b42081528da51fd610020e09074e828c41c6209310684828b41c6e7c15269a82bac2dd617730fb982aac1b560bab06559eb24cd920a5d052a8a722c3eb0c0104ce9cbd42ed20d5705bb82fdc2eba0add0f9c9305413f216f7257ac8824de5172f584ce8394c18467c7505ee8274c1ba617b706ae823742ea60a2d05af934d415d616eb0f9c9305413f217730fb98a39c6666085f05d5825ac14d60e5504aa9625418b60a5b072d8346c2e36089b048d8381c130e0a8704938289cde521f03070c821643ed2517507218c022a2eb0c01074e8308c14ba1fe304be82b0c43821f8f0fa882c647da61f9504a0835d413d217c1060e909d619861734be3ac30041d3a099d255a85e943f4a08650beb87cbc3dde0a2d152282bbcf82a4d35057585bac3dd61f39260a827e42ee61f7306798a39c11de0aab06d582eac12d60beb053583b2c1caa095528da87d44111e71b5052e887043fc6097d048c8373ae36b6eb51c09546d63fa24199222a8316c1bda25eab75ac2004188630090fa08373c13020c850609828847d5d4ab58600952d413ae1f39260a827e41d5e6cb5b04c827ec946a17faaa5ac3004826a0d31059882e24145a09370f9c827e42fe20cdb076d8276c1a36089b054d87e9c1cb60ac7075d87f443ea20b57269a82bac2dd617730fb982facffaa4754a69ac294c2f26614906318f2228a6b0e53044e827b41bda0833062483644ef2a6f94a09adb8d4b8aa099f2e1a5b8d6b86a4e3586008394c195a0aad044e87ce4118e0ec7251ac346c1536091b04ad908d63fa235e30418570d63e721f3517998cccc8c5277d5073185e4c15d6177305f59c0d61cc617930b7587dccffab0e1b1c098310c65514fd584fc88942efab0d2d051699754f6aa0aeb21ea85dcc642a0cf5074f827e48ea943d5857585dcc16e621052aea833d4b3b155d584fc97b92cbab5895062d8296c1a36171b048d82f6c1a760e0704c38359c1c760a872caa90354f5aa177305759ed52f5ab0e9d0555836ac17560a5d10048394c3ffe0c330419827b4113a0e6d22aa831241d1e09c906a287ca43fc60d150676839c4189940d5bdaa82bac2ee60bab10e09ab24401157559e0a98a245f314755929983a72f6ab0e9d052982e4c2f260d6306318816410262a94beaad5764145a17730639826bc17563c3330a4515561ca60c1d364a565561802175106a8922541892094107369de541d920bc1125882272ecab0e45041155956148e0e47068d8226c1cb66a558fe8820c41d220d911a458300284ab3ef9062d5f1562faa4e94ae2ac33d4a4f1) (ReplayFast.packedGroup 6 0x572304ee837741b060b830bc187e0c17a60b9704ae87d7417c20c93067c823e43e727923051292a72ae47099d07299a48c17ba17dd04e98315c2ea60cd33691825cc3e5a7aed14155b48e19f208f905f087ce4eafa59233c91ca54ce4d959238512905f2d2475e2306009f88cce860911068899652fc4708f904175788e1ca67223065682ab4112e0bf70f7782274118e0d1b048d90eb2e4470c0129e18310412220d110b8882e043f021f3905f085f4418b60a5b04ad8346c2e360a9b07038261c3f4e0c07054383b1c51c60e530516834b4a79a0a6d060e820ccae061f9520cc54f0e1802099d0649833e411f20dcf05f09670c2ed2175d056e87ce495e959c3b2e48a54ced521ef106f88246c3e360d1b044d828ec118e0c6736468309415a20ed137868a6a2d5870c0104508bb82e5875c4d3002929b2c5870e0939a1830443e121767067382f9c3fce1f1704cb87e5c1672474337a198014ed526b433936838941a4a42ecb7a1c31cc3e720be135a1954b2ce870be135a151d0e2f426b4327769bbb2d68708a520de8a002e6870c013bc196c0c14820e410618834c416620d8905c483b5c1d6e17b730a18a0043f4e0d1b066d9990ac2877f8306399b90c9f066642b721dd90c16724eecbb21c7ce416727a42b321c27e417c217f0bd21ca914145a0937269a82bac2dd609eb0bb987dcc15e60a6b0415827e417c217f1076d8276c11360a9b072d83aec3fa21f5121fe82d5aff071f2d0f9c837e49a314f83bd4283b6aef070c0104208310412220d110b8885e243f1217e705cb8315c17021f8132ca87ce4b3054d83862d8256c1a360a9b0fd383b1c51c559838be88316c14b60e5b04ad8346c2e36089b054d8381c130e0dc70fd38301c150e0abb06d383b1c810609e705f09a20c1ca60df9214092fa4185a53cd05368307410660a752b8187e52d1070c731471827e4145a437d0b8b5020e1ca628e31539820cc14da0d2d29e655c0e13da0bc304ba51c0e3e860de9076c56c0e16720e533efe832b4155a0ead0fe982fdc175e1eef046f82b7c9206089d04638346c12362213271a5240e3f660a25049285c94114a097305f0966f42e3a0a2d062f9c9c49a6a0aeb0bb99dff418b60a5b072d8346c2e36089b048d831ec1c0e098706e387eec15764ffd0fa89066412ea0ac30be18348c3f2a0843058c945e4ff294ffdb1fe8263aeffb68dd0fe88246c1d361f51068d8266c131e0cbb0fe398ff6fbba4754a1fedeeb48ea97dfdbf7e82fe41aee0b2f0437839bcd3fa08f13b549f554c00969fd8f9c903b4837a28011471823c4faa97efd872993fb43f660a25049285c94114a09730539839cc977a17a124be824141a0a0ad705bb87cbc14de0d6f074482624548a465d0f879bb7412360b1b064d83a6c1a36171b054d8266c18b60d5b066d832ec2ef60c470bc387f1c10620e9136be828b41b5e437dbeee934d4bafb279123aa5b5f614120d0d221e5d5f63f4e0a671e648346c13360c5b061d94a5292fb41bd2b5e905f41c1e5d04a0bec26741ca633332c4a8316c14b60e5b068d85c6c1136091b04c38349c150e0927076d8289cad3a0c0104ce8308c50020d5d046e87c0cde520859283e82824cf5a0c08a83ec30041846091d070e99ef412820d51058c83684ec0967bd86008308c1d2209e90be0909d2977b0e53379e8395c15ae0dd7065b836dc10661fa706338346c11360c5b0f8d97a52b37b08c707638346c1536091b04ad9a372837b1fa705338346c13360c5b061d8f022ad7b0c0104ce8394c2f4a1fa5043287cbc103e0e1f05ae820cc3f4e086705338346c2e36099b06438389c1b0e0c3b205e839b4143a0c490ba8829d2817b0c23049a9da541c696f3d87299b674120a0d0505bb87cbc14de0d6f074482624548a0be1232e87c3cddba091b058d8326c1d360d1b0b8d82a6c13360c5b06ad8336c1976177b062385e1c3f8e08310f8883a44cbba0a09221e87eb410e24a59052782bb41b5e6289057585bac2ee61f7305f591d5414963813067489202887b099d0486829c4fbba403d0fee940f62fd233e3042c500f61d3a099d0bde8297417561fab0bb9833cc18960aeb0ff5934d417262ed906d785f8c2efa27d8beeec2674107a0d6507318390cf1ba1fdcb2eec28b41b5e4d35057585bac13d617730fb982bcc8eaa0a6b04159eeb2ddbb099d346e8316c1cb648dd068d8226c145a0dc7055d836bc9a6a0aeb0bb982fac8eaa083d1c09881241aca1fdd06219e3769faa1f691bc45a376846a0c00a46ec200418020c5b072d8346c11361f3b076d82aec18120a09073887cc4dcba0941041083a842ee20ecf04c0836641b5e0845060987da4782a0aeb0bb98252c11960beb23aa835e4702620490bb2822e4110a0c431cd75b97618020d8106e0836649faa0c98a32ec3004133a1f512c5287f442f860c5b052d8396c1a36171b044d8246c3eb60c7b05c38211c1b8e08a706cd82a1c1db60abb041c87f74fd320b1938d882164128217130f9e83a443f820d350b9a87ec4176a0db5048e824341812174d0fb85b6761ca6619d040f8387c10661fa705338346c13360c5b061d82f847811619daf4e8383c17c25d04af4ec2f84133a0e53244e95a761b060b830bc187e0c12ba1f5d254ed6254b14a0c5b072d8346c1136091b0f9d8381c130e0edb37949ffb41c3a0a2d3f4a9b152913b099d06118a9148c52280106ae8237466665895062d8296c1cb60d1b0b8d8226c12360bdb0f9d8381c130e0d27060382a1c124e0edb05139bca43e060e19042c87da418020c232d4c91874163209411f698370413d217c105048330c123a1734a30ec2004184608233ff6824741c3a0a2d05af934d415d616eb04f585dcc3ee60af305d5825ac14d6082b33a682854162a0d7504c092254f6997fed860083024dfdb0ea1064c53fb6a1da17a1277692fb416ee1f2f0f9c827e48ed94bed860082674edda099d2ef683774ddd95ded860082674ddda0b690bb485c3c2eba0add29428226c15760a27061187ce47c72))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x604aa825c2d247295604b860082674ef1617a50fd29ffcce115778ba3c59ffccf02a5d04a3c5c884c8c517b8b92159362ab7171ff53d825ae2e123632451b248346c1a524a10a1c5c37d419ed7d8ba6c59762e11361f1b24c55362e17f60ac719d0832741ca66f79127082ecc7145498bb87c9a3e2e3170c010f8d82aec1a0e17c7223482504e41659950bcc55a2e3fb60ac7255451a2e1802099d0bd287e9411aa176eb945c3b549c160ad4b145dffcc89160cf73c0a87ce47cae089b055d827e47c71448b860082674fe1617a50fd29c22ee152176f0f9c87f844eb17f0b84fc9602abe173e5717f98226c3e360d072285830041ca676f913f5837b413da083304b68312417b60d1b0bcd8316c10621fd11c25990928a170c012a769d02cad29690b876a82b54821617c105de98fe282170c012b0582e641b420940a705c3004a416099cab05c2674e4160ed5056a82e641bca4a0b8f7e87f72e417372f04ce5482e192a5b48b105d72548ef1420b8bfa87d446de676f9100587f42e8170e6d051a83a446b226f45046a5602ee016480ab405c2834a015480b8f9c9b462e01717f539ca5402e3e721fe12c7c8f602ffe70e9d052987ffc10aa4873065182a8c1d4609a30bcb8215c136e0bb70587825bc143e0cdf0bef8277c10d21f3934b987de41d8a48f30bd09ebcc96e60a2d06af82a4c15d616eb04f585dcc3ee60af305b9832ac10567c72bd79c3004124a280129b9834743f4e0c6705338346c1136099b067c8316c19b61f1b061d8233cc0b2505904a0523ceb6e60a2d0f96834b4152608f9067c827ac17c20af30415909cc3f3e0c0d102c56dcea6e6667925b9d66c4b0e66c48a9b9ca0043f4e0c6705338346c1136099b067c8336c3e360c3b046782f84eff16973a54c9a1cc18e61793057585bac13d617730fb982bcc16e60cab0415969cc13f26d18ad39c28b41abe7c73213987e7c181a72c2a139c33d48fd17c73840085fd4b89a1f9f067a82994111a0d550ba08fce2b0e717f52bd15a1ce1bf265b2a439c294c3ffe59b304418254c1d2e0d97045b82adc141e0c6f0ff787d7c17be16df043482ce43e720be104fc956ccab5225870bba833d4e5860b9eaad9c25cccb671f2d05f09a58cf73159b38fff9d18c3dbe0ddf064b82a5c2e6e1f370ffb85ebc3f5e0def0baf82ce43e720be10649831cc13f217a93ce982c143f8a1fff2a1982d3c19f268b306cf87ffc185e3f133859994cad1670cf538529af42e1670e9d052985f54afa20d5304aa8298c1a8621c90bc982bac2dd61eeb0bb987dcc19e61f8b05d58202c14960e1b0bb58297469e60d2304e183162ca670a530fff9f1541b3e09f52c4a8316c1cb60d1b044d8371c15760d5305318350c2f260aeb0b7587bac2ee61f73067987e2c1756080b05258386c2ed634f306919f774c40954338fff826141d0a0c2f047c87ffc80660d9f067a9c294ee8940338729827d4acaa757d2c4a8c8a410660c5b052d9ab141a36171b05ed8ff3c1b360c490ba887fb45a423fa5045682fa41d2217b105f287f02f3a76693051283004133a1fff38298367c13ea5895062d8296c1cb6095b068d85c6c11360a9b048d82e6c3e760dbb063d825ec130e174706e382d6c2e761fbb0fbd82a1c1db60abb05b39f64c185e0eb906c7823e494a60b4f1f899b94cdaa64fd5042c87f74ffda0c99041e9c6c43e7a0d81075090e4ccc860a5f04169ce4adaa70c0104ce87ffc3ed209991c459f94c1b021f19050c820f41d7a43932fc98297afca70a532d2983262dca7099d0529836643f321f69045e8e0ccb4a717bd2d318354a94a70c0104ce8394ca0b27ca304a087f743e320d510bca87e6417420d7d0bb8835c41aea0ab3040e5c14e3ffe5a92a829c3004133a17e905f498212bf270c0104ce822f43fd20bbd0fcc82504ffda0ea104169990ce7270a7106c887d242e694393aebe8f052fb27099d0fa89998c8b261fdd0be187df41271459384ce8394c18460b3d045e87cf4a2f20d99052c82c64b14a3ed30fe185cd41a660d72b349c7ffce5260d9f2d49c33d4e14a75133ba25ca4e3ffe09f52b2a9d5f4b12a0c5b052d8396c12b60d1b0b8d8226c1536091b05cd82f6c3e760dbb04bd8261c170e08470ba38371c1a4e0b5b071d85cec3f761f7b054385c9c12ce0edb055d85fec154a79632a899044cea2708f906175544ef6c625e31f25820b418920d913d3185db4ebc645791bf55044e133a0e53061183964d1c65813074883644912a3ed31325831241ae20b530b94895141d723ad1041187f7412ea17433e51830d414e20a8d06595604e1802099d07298308ce3c60b533af1831242ea209290b94895141d725de3041187f741aea6f953e51835b4115a0a7105ca8370440895de386008894475a250a8baf1c2674f4c6176d0fee83b2444a20db104d882862e3c70e530fff820cc4c960bb306d9826cc185e0c010fff83434121a08ad2a71835d41d9a0d510b78825041d92505904d682d3c2e0a3f13106c5538e18020b9507268250413626642b471c3004133a0e5305c88e22ccd32470304ec8e0cc128208c30bbe83544a6020832bdb1c3004133a1f5112f18f92c128a0c4906c89e98c2eda081d0fee83b242de209b11d6882502f2c70c092cd898652d2c70c012c209f8a4617e59b10604831241ae20e2904a083a44fa3156638f8d9998e157617c736315e98e2eda6f94ad31c3a7414c61793057585dcc17560a5d0621835946f116c638fcc9fa6410b17463843485fd4d5467aa32d169715411de085f061b85bdc1d5e179f04cf82abc1a2e09f931d15de8e53660e52abd1c7cb4b362286b142c8f6048c92089b049487c6cf09163a38f9c8324cdb457da3872d87f6c4aa56da3863982f84e34645a3067c91f928b470d4f2ad48942c52a676a3142c5c68e11f24629140082ce4548a4ea32ad69dba29d472431384a5da8e2f620db1260a8345c94597aa38bb397154146d6aa38bea98b0c3ef242a3047c8235a854723672e515f28ea07a099cae51c26741ca6) (ReplayFast.packedGroup 6 0x9f905069e1ea88f742bb280d5e1ee10d23ea0ac3dc20dc3e7263baa43dc226cefca33a0a83ddc7e418cd607b841887f44ef760a0906049272c7f9977bb866d8276c1a360a9b048d8371c160e720b2ba55ceee3ffe42bb0b8f58eee192643bbaadd936ec3fc256bb3105536ee3eee42bb3c0a556eef3761f77215d98aeaf37746bb2b5d9082c1ca617f53b7c918a44fd60ded04f6820cc12da08b3331455aee1d4a42bb0bb751aee10aa0c0104ce98aac2f4a1fa5385489d62c577438b3dc550aee10aa6cbabe5dca004f92a7c4ab65dc20041d3a1fff0649831cc3ffa532b0634829a41cd2096906b48239c15ce0a5704ab839dc12ee177706fb85fdc101e0c0f04878343c1602179d04348e0d4cdd5433baa9d994eafa770de938d882b62da7776a9291d9192aea771f39200d554ee3f9a7462b29dc227c106e0cf70bb782a7c195e0e17045787ea416721f39231d8a00418ce089b0f8d9daa4f895463b84fc913ac947609cd368c528eee896601b3275548ee5002664b32d48319af8776cdb0bcf570ee120e0d07068d8226c17b60e5b3fed510ee18021fd104189ff6c1aa20bdb04a08346c15826814bfedc30043fa208310ba8835444f5157db84ce9c82c1daa0ad50fcc82b9494154bdb8604828242f620db124e58812cfc955ddb8b9794b6c10920e890fd48324c18e6685b06fe827e4f28a0a09060487ce41802099d365590c6c1daa0ad5068d8339413420cbb119587e6410b21efd282954b6e85b61f2523a250b6eb9b655052aa25736e114a4744b66dc26741ca61fff04418360c2f060bd30be98265c196e0c0f043785fbc2fbe1f530f6f821a419260c7304fc962acb8b61f3935628302414123fcd072d8226cd18a0e2f06fe823e413f21f3920769716cd58a65450504909147f9a1f3104af8316c14b65f6510f1934d41a36171b0b7582f6c1a8e7a450fb98b13c1912174b06e5832ac3e9e0d6325e55716e12362117060482824c29608a524e55116e2e3a0ca5058e5616ea33608c6b42dd016c17f20ed706bb82cbcbb35405ba3cd85f5c3e5e1fe1335591a2c194a2b59355251e6ea7361f79047c833e414ee0ecf2bd554e6e9b360bb70587825bcbb377c1b2f55997e29b370e533a8d82814120a09d705bb83a24131208d304349066aa3370d1b048d9c3e2833744150f9c9e514ba361725347c8226c1cb60ac72d1887f441d22571b068d8356c1976177b048382c9c89361fad067285c7410ea08d4a24dc282418120a711fe69ab0cf9460e9b04f18266ceb020c790fe39414ce4163c78ab8dc300412360dc7218d82504e416170706508266c13761f98a18dc246c1b8e57f8ae8dc27e4c1322fa1347c5d46eca3608692bf25946e18020a530ff09f06c1a620b31055b821a43fe20cdb076d8346c11361fa719d08a004135a6c1b2fb2824dc9a6a0aeb0bb982fac1aa60c85106c5f06ec4961f2536a25b06e1ca60ac706339c92c6741641b84ce8341c2f8e23e33905837a45d920ad4a80dc5cb419ed601b8bba98592803708550fff95fac181e17ef3a3187b7aafd71fff32f583a943eee16ef04f79b7ac2eea0cf50fb7937ace58664153b545b7ae95d65aeaa6f5c33d43ede6b433961597ae10020e9d0fff9ffcc18d20a690734825a41ad208e7052b85ddc1bee17f7058085e74cdd70c77047c827e461c55aeb84008a42c1d394aeb852985f2c52b21fcab175c294c3ffe0d5306a19609415e94ceb85298370cd5920d52b275dcb0cfb5944eb847c82f3af1d70dfd0ffe85ff4d2d6172d21028327c3e3e08af059c8a7cc17561fab0bb9833cc1ad60a1b0ff5975ac2eea0e2321b59cb0c123d436b8529960941aa55d6b85f0915ac191e56632ab5c226c1cb64e4aa2b5c5fd4e586706b048f5a5ae17c25e6b0bba9d104e4d60b6f3c029bbe2bcd70c0126c59b12c11360edb045d82aecacc6654505049e2ac3f31726bbfd5901ac9d561f1f064782ce453e60bab0bb9835ac1436706b048f83034a9da28cb23845c1ae168617232c128ca2280d74eab04575feaeacc6089b0bfa9362a9f570c01069882822af571fa904088379c1802500b069885cc42f020a890bab828245f0a0cdb056d8276c1a36171b054d8371c3f361f7b05839c82c6cee0ed521958f4a28357089b355295a2abd570ca538fc9aa929d57086934055daae113e1ff50bcf59aae1802099d0bd287e943dde081f047796e2c2edd62ab86fa90aaeb80a7d8abe55c3aa41b520c48b655c30042e0e628504cd8370413760858bc55cb104dfd958ab84ce8394c1b0617830be9883cc190e4f79074357cae1ca60ca30fcb836dc1a1e0e6f060f82f7c2ea6632b054f87ff4a6571fcd3ff958cae10aa452aa195c28d410a17d2b844d9f68aba570ed5056a87e6410b20da10be0825028a5709f90fff96d2c3f6608a504b99032cc9960a090f989272c7f9a4ecb062d8296c1cb6095b2b2c8346c2e36089b054d82f6c180e0d47068383b1ceff224d704978333c16be08f906b182f3418260993057585bac3dd617730fb9833cc1616174b06e5832ac16564bcb04d8976c42faa3c72a5e5c38241d3a0c493f25827241a520d41044485c743e0a09ad0fb687ee4191a17d5049e823929397091b0f8d8346c11360c5b0fed87f44a0960830a765cff3418b60d1b05ed9dfe449ae092f066782d7c11f20d6305e68304c13260aeb0bb982eac53e60b392b255932e19b60edb068d8226c1cb61fd104189ab0c1c523fa8a065c302419b60edb068d8226c12367da2aba5c30041daa0ad504e093d12b6974b4b0f9c8a1aa9697614b22a582824d2960a090f9c8ff344296095b062482a6c1a523092a2a5c3b6c11361f391ac05a52e17b60d1b062d87ce47f99614b848d8a484a4897e4b86008246c17b679c8a725c7d4467121fd0ab25c3434f2c9664bae259f7428c974a4b069285fd46a2e7dd0a525cd05cfba1724b864e829b466b1624b86fa827e4a0157c4b8452956a2b89717252b945b12e3e3657d935c55d12ec516172504528a00414e60e7306338226c3e36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7397072082f5cb12d73978fff9f65c13de0def294b5f65e1802659706208205c857667c7070b5965e1802099d0f9c9fa5c1d4a17a50fd287cbc1c3e42bb3d7d5fa5eb52e4e97374bc307ccd2d4e97ab4b90aec195d569784fc91a5acd2f0b393f8b51a5e85760c93324b56a5e10aa7bc6b54bd0aec1c2d4a97856f913ecd92d5297a64b98a5e10aa73baa14bc7c7c153e0b39388b5b25e85760b1ea64bc7ffce78e1fe10b8f5925e153e08693e5d90eeab12f42bb3de3820da912f1fff044b82cdc2ebe0adf3f8bd3c5c1bee16ef3ff353c5e10024717074085ddc8fcd4717874e98c5c10ba0a1f298b90aec193d5317842a99f1ac62f0e9d328b87e7418de1fef0fd490aecaa4e1f1eb28bdc45c2e5e1f2f215d832bc2e5a5dc6b88bd845c3ffa4416b08bd2b9ce82e0dfd317382dbcb00e1fa914f9831cc13f20bab0fd585dcc19e60c4b0ff582f843e7278eb1400834747db21fa6ba0bd905cc5ce0b6eb20bde05cd02d4417863996f9af02f1f8905739849ad02f0c7307299805c17a66fe6b00bdbf9c1bee7fe78f7790aecd9cd6fe78fff96f9c2eee57e78bfb8303c8fcf42bb33e3823dab7cf0c930fff9c79c1d4a0bd70b9785bbc13de17ef060f821a493ce08550bfa9d4ec139a704918899b4ea93cf67c705b75c79e85764ae73b7383adc113e1fe104fc87ce4e9cd76e78fff9eb9c2e3e0b1f29735eb9e3ffe62e70f9b90b9a95cf1fff2813837baa5cf08f1329d58b9e3fc26b26a173c7f8413f21f3937b35b39e15be6927058f5d39e3ffe60e734738220c3ebe43270b6f5a39e3ffe6f6704f785fbcd64d60e78fff8337c2fbe432704ef5bd9e133a0e530fff9499cfcce0b830bc182f4c2fa6086f0f6f87ea42e5a75270639837d42faa5c5b20b387d3c19f255c730b38257c15da0895221d8a62418e9616785e691f9282cf09b92e335f99e3ffe69272ce3827342e5a0e2d0bd787ebc14be0c732653826e4f24e7066a933c394c3ffe0ed335938377ab8cf0e530fff9c19c17a617d30f6f85cb41bea5c5b25ed9f4ac1db570678fff9041cd24e59c704e685cb41c5a17370bd787ebc14be0c733a8987ffcad4e0dfd14f982eac2f561fab043585dcc3ee60cf305798312c19961feb06a5822e4b14e1fff06178304c108a0979070c87e641576089b072d96f1aad4f1fff269a9591415d616eb0f7585dcc3ee60cf305f58386c1656512720938363a994f1fff05a7833e41ac617a934539629ea24e0d8eb453c7ffc185e0c1304c982bac3dd61773067982eac17d60b2b0bb58a7cc8d52601b26759f89ad64f172d3e9398c9c9a4e59c6b193c7e24864f172d2ce35f49e182e17d7070f9bf1a9a4f0adf34935d49eed567c3aaa93c5cb4b38e4fc739645e49e3e4a41073e555a49e3ffe0b3723e385d7aa24f556b39bd5849e172e4226a093d33acc5d57e278fff82bd42faa47e4a713dd18c113e0caf058f821a4e89609cd3ff987c7c11e21f2d063990cea844f0c010fff8210418820a9706cb8215c904e09cd341382154e8c568278b968385a904f42bb3de38385aa04f0c170beb8207c1c3e176f37e3c5cb4fdf54fc78f8d8226c18ce6b7ab3e3c5cb4f78d47c78b969981af78f1fe12ce356f1e17ea7fdb13408bb62e78f1fff0f6f8377c2ebe6ec70b8f5771e3ffe1faf0537835bce20d55c786fe8300466665c3b2e955671e1ca61fff37638374c18ae17b706ef8283410d25f2ab763c7ffc17ea5ac705fc85f9c1dae54c70bd756b1e3ffe42c7042b82edc12de54c704ef50b1e3ffe44c706cb82adc18de16df2a63df01483564906a263c31cc3e720c010fff9f11c12220d11058885e24152e0b810fc09591c164a1725041296d1c9b060bd0ada3c2f4418b60a5b072d8256c1a36171b044d82a6c3e760dc70fd38301c15760d07076383274e4160ed5056a82674ef461fb5064a83054b14a0c9905de82e62ac8f5a472dc38226c1cb60bd0ad23c2f4418b60e5b068d8226c1b8e63073d435f11e3ffe68470f9b87ebc920e089b072d87f6c13f27cab303d5a11e18024507069882cc42e620d8904ab82f5c2f020a8939c3828dc13f208693d4296e1e15760d070be395f6ae70f17d504348324cd30e1725140087e9c18ce0d1b044d85e6c18b60831320d82142d30f56870fbc833e42eae4fab1e9482b6c2e361f9b0fbd8d9dc10a15687a843827e4a60e5a86bd43dc82c810d5a87872993eac67922f85056d83b6c15da09ad0b8d8226c126e5f650fbd8351cfef24d353cd882ccc14f248150bab5421e1bfa09f93f835021eee0e099cbf83c2674a60e5b07044d9dc1e140e0d0711f183b54177a0c14ad83c216c1cb6083104ac82142a60f487b3183c267415760d070be39c82c15aa0ed50fcc87b9494154507b883903ec8556172530bd5241e3e365106b883c25dccc0d5107868385f1cd80d41078fed820ec11360a9b0be388f8ce4164e48b303d601c163e780706fa975ec118e0ac7068d8226c12360dc706839b01ee416767b076a83494e3160de52c145e01e141a60faac03c394cebf60a05068283a24195e08110fd4827e4aff60eaf0ffa9776aaff717d50600828343e7268f9044d8216c1cb6087b041887f44ef760a09056096bec10a175fb8bfa87ea4a3f609f92c3d82f843e725c5b182c95692a3f741fb0b92969ea83f7677b3fbd5fbee1802099d0fff85e943f4a1f2f0f77837bcf5f70869384556bee133a384b048d83a6c1a36099b065d8241c3f8e7d3b390587f743f321efd056a513ee1ca60cad0556821a4141a557b21bd85c72c1f7585b2ebd503ee164a7b7abfbdd5a2c113643f9068385f1ce1f24e7ab3bdca004a0f65c04bdbdc7c94bb16757ab5bdca0041bea43f8b9bdc7c6c2f8e720b333150dee118e3d173905575ee1ca60cad05569116aeaf70ca53552555ee3fc20a0d0f9c9116c118e0ac7068d8226c1236767ab0bdd0fe4ad16089b068385f1c9cf7720b39455d9ee1802099d055d8341c2f8e690aad3dc7ce43fc25f0aa53dc3004133a1fff0bb487fdc1c1e170f223d90aec19ee) (ReplayFast.packedGroup 3 0x40087ffcc5ae0e81063485ddc1bee57e6b16bc7ffcf1ae0d77069782cbc175e17af043794c5c857608aebc6bd095c139a47970fff9fd5c102e0a970b969aa5afeaf1fff33ab82f5c3e6e172d215d820daceaf5b57046f82ce4912d5b578fff98d5c1bde081f070f99a5ac6af1fff3b2b9355c1946669704ef5355e3ffe41570b6f8377c13de1fff314b85c7c13f21f39059c82044fccd4157b74b9b95c1ade6696b72bc5cb485764296bb2bc26743ffe0edd044185fbc2fbe1edf0b969389c2e5a1ffd044f5095e133a605704ee8377411060b97075b85fbc2fbe42bb044f85f8413f21f39059c9bd9ac0af1fff33cb8225c166e0bf70b7787bbc952e175eb3cbdee5c8f2f1f77253d5ee5e1802)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = false) (b72 : f 72 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 121, 126, 145, 153, 155, 169, 182, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 126 ||| 2 ^ 145 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h85, h90, h113, h121, h126, h145, h153, h155, h169, h182, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b63 b72 b76 b77 b84 b91 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x398371a0b8d01c60ec6c1b180b1a198d04c600c6e1e8c0e8d034686a302a36028c1c8d064681230023787c303c340e1a0b0c030d8743034340a1a090c010dc3c181c1a060d0d060ffec1418041a1c0c0c0df02060406800343fe81feb03fa0dfa82fd407e83beb837d017d433ea0ffc09f5807d07bd40ff81debc0de835ea0af5017a0e7ac19e809ea08f5007a0fbae0f7407750dba86ff02dd603741d7506ba02bafc32e812ea01750f3a073ac0ce834ea0a750e3a063ae0bfc087501fe801d07ed60fb407b50dda0efef05da01da876d41b680b6b04da00da837f43d680bfb867f03ad40d6a1ab40ab580ad072d41968096be08b400b50f9a83cd01cd61b340b35019a874d034d7029a049a804d43c681c6b031a0d1a828d027f7808d007f4386a1efc0efd81bf06bf415fa02fc1cfdc19f809fa08fd007e0fbec1ef80efa1b7c0b7dfc06f83afa0c35021a041ac00683faa0fd503ea0deae0bd403d50eea83750175619d409d500ea87b503b5781b506b5415aa0d7c02d587350335409aa08d400d5c3ea80afa197d03aa0daac16a806aa097c017df0eaa06aa8155432a812ab00aa0f2a839540ca834ab82950095438aa0c5404558215001543f280f2bc37283cfa0b9501ca073ec3b280cfa1a7d06ca02cae1994099500ca87a5029f6027c0e95034a054afc0528392a0c95024a044ac01281e2a0715058a068ae01141e150e3e8385018561a140a150e0a060af040a000a87f941fc80fcb0df20ef2837940bc833cb8279031f403ca1ee4047d83b9021f400f835cbe1fbc0ae5017283ef0339604e408e5007287d903d9703b203de86d943778177b05b201b287590359781590659412ca01641e6581990699404ca1c640c65c10c83f4a0fa503d20dd2c1748074a1da40da5fe05a419a504d280ef006961dbc0ea506de86a9016f705520cde872941948094b0452005287c941e48137bc1a480a4a092500920f12c1c480c4a1a2505120112e0c24042500de8209000961fc40fc503e20de2f82f100f143b8a0dc405c5867102714038a1ec40ec5c0d88358a0ac501620e62c1988098a1ebc08c5e00c40ebd0fa283d101d161b4406bd0d5e82d10751706a202a28251402883c8b055e0722819100af7e1cbc1a450522832f009161c4404bd0622822f01117005e042287cf400883f0b079e07c281e106e1781cf02e14070a1b3c1d8582cf00cf41b0a05841985c13083a7a0185069e029ec1278027a1e840e85f0f1e071e86a141508050b031e0d1e872141478047b8321070f4090a08840c3d87c1010f410781e0bc00783fba07050d820582c06081a0a050507ee03eee090401050dee87810381606041a0505ee0502fe03dc1ddd06ee8177008161c040c0502028201000170ffc07fc81fe437f017f301fc0efc867741bf00bf3c13f003f21ef9077c037cc35f015f202f90e7c027ce00f81f7903bc86de02776037801dd0f6e0ebcf83b701b741af205781979805e079e41cf21c780479c00f03f721add07dc03dcc3770177203b80adde1db80db90cdc826e006e61eb80eb9035c812e022e7005c0f9c83ce4167005bb0f1c071c818e068e7e0a3802390e1c830e010e608381cdd001c87f60337707ec03ec86f6417b007b30eec02ec86760276787b603b640db21ad80ad980b60137439b20cd804d9c11b011ba00dd0fac03acc36b016b203581d59f06ac02ac8656412b002b30f2c032c8696414b004b387160316408b20858005987e603e640f303733c173007321f5d0ecc07aec1b300b32099900cc0f4ce075c1a99054c80a60326604981b5d044c004cff87c603c6416ba07181b1982c600c643a320d180519c123002321e19070c030cc06b814321d5d010c0e0cf060c020c800643fd037d306f40cf487ba41ab80dd3815706ba432ba0ae8095d805700ba43cb81cbbe065c1a5d0e74833a013a608e800e90fb483da01da70db406b4829740ad03cd307340334869a029a7809a071a404ba0c681c5d811a03ea40f521ba80ba9c07503b520da9062e02d4c08b8335209a81ea9f83aa0217400ba02a80ca987e7002a41f3a079c1b9dc1738073a0f290ece0394c365006520d280529e09281e290714868a028a602281c2906148367010a702ce0cce820a40050133b00ce0f4e86f203a77c0d38179203c90ee40d4ec1538053a19c90e4e04e4e01c81ec9076481b206b260ac802c90e640664f0264006487d241e900e930da401a4875241a900a938252005243c920e48064983270312409380893f8212001243f1207881b89822702e240712009c1f1dc3b101e3a071d06c402c4c3310131201890f440744f0d8e0d4482c74151005130e4406448122401101e1381c206c24161203081d0983420142412100213e1e08031d07048182068260a08020906048102000270e8e07f881fc437e017e301f80ef8837c017c7827c007c43de20ef006f186bc02bc405e21cf00cf1c09e011e200f10fb807b8c0ee036e20b700371f875c035c40ae20d1c1971805c079c41ce206701a71c14e004e21c710638028ec1238023a04701e1de0e1c0871003887ec03ec607b01bb1030e82ec00ec70ed806d8866c41360036307580d0e81ac02877c3560156202b10e580658c0960116200b10f980798e07301b31059880cc008760530093100980e0ef0f18060e810741c60103b03180d18828c404603863800707fb41fda07ec1bed82fb00fb43bd81bdbfc18600862083100180fe8c1fa00fa205ed0cf604f6e01ec1eed077686f402f461dd00dd102e881bb06bb7867402bb413a201d002ed83b401b4415a21cec0cedc09d805a21cd106680476c01d83eda0f6c1f51f03b603a886d4416a006a30ea80db6835440aa032a38254005443ca20e50065182db0694414a004a3c06d83ada1c5106280228c10a000a21f9106b607c8e056c196d04b6805b079b60e6c066d0d360536fc372017220d9102c80cc8c132003221e9107480d48e0a90026d0148871b072460c90049104480048f0f88078881c44062018db068802368244402203c23821b038440c221a100a1187040304410200023e006c1be105f080f80778605e019e104f087eb03eb700f00f7081eb437581dc303700d7082b800b8787380338409c200e01f6183d801d8436c20b600361c3ac01ac20bad02b00630c08c0075a1dac0dadfc0b58335a09ad00d60f56c1d580d5a1aad05560156e1cac0cad025686e802e8608ac00ad0f960796f03960ed083a840d40365b0d50059682a8406583a5b80a8022841a5a00a01f2183c801c8436401643e03201d2107108188068860a2002210e10830801087041007e081f043780178301e00ee08370014b7824b01704338209c001c187b0004b41d821e2c06c1c3580058204c10fa007a0c36803a820d400e2df8250018b402821e401a2d839001904145a1a400a41c048038820c4102200420c0080045a1c2c1f81e0f800781061686e0010b6082c0b8101c087600360702c00cc08260403001d0303400d40800b07f37c15001f9a07cd0de60140c39001902048104400040e0bcc1f01038086c000f360b001dcd01800e80f068002808240402003c0307000300868041b9814038080070040b9a19cc0c0181000273410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9b0639825cc10e60d0b0fa58282c6f222cd10704824241562168904148d8a63f921f389314c254c73e20897059b8b02441921f93052d8256c1ab60b5b0639825cc1ae6177304398342c15560a9b0bad8366c2f56090b1bc88b3441c1209091b6487d4c2d460d8d17c04db2610020d0904ee8318c1cc60c7d06c687ad42f421fd51c64c5e042ee208b10b4448326100209dd04a98378c10fa167d0f3e8c5246f223a491b2485e042f4239498f5a8a526791209aa98a4c254c42931e7304b98236c3ea5364984008280450913a4984a98f22412a6080b07048b12659a234498f8587d4c2ee60ada9424c254c691226891ec4831cc13560a5b06da87ad42f260d8d19844f6261a120d0b05558b3442d1208290bb882b943e56097305d58ff424d1309530654822c46513090904058f22618e62c898bad87d4a69130e6504a98e42418c6096306c68942418e609ab052d87ad42f2633098f9687f543ea616ab0b3987d6a4a130a9b0b514e42610021e9b04cd8366c18e6167304b98392c16960a0b0fac824241b820dd89604c20041a1209dd055e8246c16361f1b0639825cc2ee6080b0b8582dcc59a237911ef8c3824121235f185588cf442d1139f190988d7445722080106848277412a620711db88224415221f53147882af4123624f186398296c602128f194d88c3c62f8620f18fc98396c2ce60b4b061282f6276e3080106848277412a62cb10498834c42e620a091c38831cc12360abd0fa98378c3f260e5b04ad859cc12e609eb06cd8be04156a0bcc9c38c254c14b6307196e887e4a40e331b104ee4fec613ba1f390fa58232c18e616730f4d8296c1a360c631ad8c7e4c10fa0abc9cd8c34341be929b19c488254a6363175b046d831cc12e60a5b058d88c4275630cbb05184aac616a20a489958c31442fb122b18551836341cc52cb184008342413ba2cd11bc88382412123bd1063982aac1236175b055e8a4c41cb60d5b0b39835cc3db617ab1a184a4c6492209529898c7d6c3ea5213184ee8254c1a16170b0f85831cc12e61773052d82c6c15b634909a18c8d442d12177106b885e042f823fd186da87ad41b1a1fd493e8c7f8c15793bd184008a54467a30d7111e8c7ac42f013dd18bd087ad25ba30be30fa94d7465d220ca310e84e7462f0217c10f5a4c7461b1a0c0c90e8c254c10160a0b0485831cc12e617730bad8366c16b63b509668c3424195208a90b444e34612a60d0b0f85831cc2ee61e9b052d82b6c76a30c6315a8c7e4c66a30bd30fa948d461a12095306a482d243ea60de31fd04a546100209dd0405826ac14b617930fc98a14412e61eab058d82af42cfa0db50f5a836345e212851868485c2c2d120ca917c8c2ac412113791840085b841bc2178095c8c277412a608730f3982dcc18e609730bb98296c11b61f1b1a484fa4671220abc9748c277412a6080b0485831cc2ee6091b0bad82d6c69230abd1248c7e4c71230de30fa94a24612e60b1a9848c377468421ea310084bc462f4237118f9687f524e230ddd067e8b44256230e0b06b985eaa46230abd1e88c7f8c3f252d118b7e87cca6a230c0106d185a342d66176105d687cd27c230be307194b8461bba17590b8182962742308010f398212c538217809e08c2ac42d112c1184b98256a68231f8505074904618c6381197308256a50231713055e4c04617c61f929008c220c2d653fe18bca82af25fc309b10be64df86141e089304474ef8611da17e10bc98b78410b13de186b98312a5bc30c4b06b98356a4bc30c73052d4e78614b629e18639820aa63c30d230f99487863d762fa1051d832744dc30ba70f6e4eb861c5217d09570c7b74193a26609170c218418613ce186a9831ec12f60ddb049d8261c3d4e0be7068a87b742dba0c9d19504ed86165222a1068a832743f0e1edd049d85e9a4ac309b51cb0c366c12e60baa98b0c218442c30e5d0b944f98610b208989730c25cc1b35366199c0829224cc30a5d04e94e9861aa6167b05c38369c1bce3f21052485b741652095d068a85ccc13a53fa18be1838ca5f430d53065d87aec1bb60a3b063d87b9c174e0a4904e9825742db939a18f528274a53430c0106ee832542d2a16df054e87b7454420df49550c5f6c138d32a185598274a45430d5304ae82ca413a60d150f738376c130d30a1841d82e1a4143095d04e94fc861b4e0de71b90cb0043db9272186ed8341a76430d2905244ac862d76167b1380820c27a43083b05fd4b4861a1217490fa4838ca724308010fd085e84110921218f9285e1415092e218608824441181262184a98e30412c52a2198e08271a64431673046582ce278430b1b1610c25cc11b53421852e87a8c2d19382184ee8254c1a163f4106398230c1986228093e0c2774157a1fd513c08346a478309a50b944f7061002340106844d7061002168106eb8bb02538308190fcc4c7062fb609a690e0c5f6c190d3ec184ed823025d8309dd04a988b04198628c117c087d4a458309dd04a98298c1cc608c31c60c26cc3ea528c184ee8254c198621409fa0c277412a60d0b0b8587c2c18e609730bb987a6c16360adb0fa9826cc5f020e6310a0c328c15793e41872e829225c8316dd0f6e899061cba0a9d05244a9063d520da90524489061a12284104a94b106580216dc9a20c377412860c430bde4a10616a616889820c342412a60c890fa94be06136617c304b149e062ce616aa9dc0c31cc17d52b818b398266a67030ddb063d48e062f021f1b0bb982dca6b030e4d14c0496061bce2c0114c0c5aec2cf60da71f40c28c4186216dd0f6e834a4550309c905244ca061bb609da9140c7a6c14c53c81852287e0c10b134818fe282e1415c9388186dc834e251031f530511830942fb13f0184bc85fe25e03167b061889c061ba20a489d80c30041bba09e906f485ef43f4e086706338376c1076093b065d859ec1c760c311300c292415a208c09500c7c942f4a1e79057c4f00617721ed89600c90041aa53401940085e0248030bb30bd98274a50031e7304b985c2c2d11) (ReplayFast.packedGroup 6 0x1fa31fd88368419a12f758f5a85ad42dc237910fd1829cc2ce60df30465833443e7125758400827743ffe3185058a85c543e2a0895065e85e5c10ae0db70bdb87d3c113e0ddf0bef820fc127e0b010640820f4127a0aaf05d48f2545eaa30d51b9a8288c5e6a0c730595826ac3dd6081b0f5a829e4556a0ae5065487fc47fc92ab586848254c2e4a1f250fa987d6c15b616730bb98c7143e160e490b444bcd6591209529b9ac342412a61fff1d6a87d4c77aa0c73068582fac14361f9b166885a241c922fd5057285c943e4a0e3906318366c14f2097305d58256c2d6a179306c68324c2f3a21c504564bf563e56097304ad8c04277ab16f304c58352c165609ab0f4d8296c3d6a0c630fc985f841c7217e30572833a4195232b09d6ac5d6c15b60c730bb982cac3d361f0b06318b3441c720ae4986ac34247d4a3f55841285a225eab0d090584822a4194a2f95061285b6412a61f530bad87d6c11b60c730b39825cc13561e9b052d830ac6cca1ecb0f5a8318c3f2617f1051c833e42cf2088506f74c15617920abb0bed82dea5f2b0953057282cac2e561f2b0639859cc12e6175b0f798362c16960bab04ad831443d6a1f930bf088a542fb20ce9194ac5f8c3ea522959f6c8254a792b095317b282f0c5bca17c9045483294462a0ae5059585cac18e616730bad827ac63c9231584a98371418661f530bad87d6c18e6167304d58232c6cca16b50f9887e8c6fca1f390524829e411a20c7b06188e0561bb60cba940ac7ffc13d60c1b1ff2c2c7413992fe58fce85fb26fcb0b51054e82f242fea177b051d8371a7bcb0c9d0f994b79612a626e50b39827ac3eb631e58fa98254c17a608330f664db9655420aba9372c37cc2f1608cb06d58266c3d6a16b5115885f843f460cd1125c87ce43e4a089897b2cad941cca0ca91b628b34256cb09531f1282e947d4a29a516328d9942ce609eb0fad87d4c3fa62e65851987b326ccb0c0b042d8396c1812179305b885dc419252c6584a98c1942ce61f5b061287d4a60cb095306d58396c3d6a1f930bf087f4c19f21f530bad831cc2de6098b06a5833a464f129a586848b2941a9216889f52c254c1a161f0b063985dcc14b60adb0fc987f4c3ea52ca59692859cc1be60c0b0bc58232c13360e5b048483024456217930bf0833441a721f05044c4b4961a120b0b04f585a24524b08c904e64c49618c621259c0887e4a7c4b09531a1282b9416561f2b1512c31cc12e6175b04ad8c1c2584b0b710b444d09612a61725065287c94788a0a7918a28ed147d8a0e4918e2859cc1b1616cb05e587d6c19d21e790fa985f8c3df131c593c28871612e222c49f62c34242d1236c5868589b1618e616f306a58314417b122c586008fbe41bb60cbb0518830c412a20dd10f68829245e8b08c10b3d820ec3fb53b4596a2859cc1b5627850bf887ad25a8b0d0905858362c2d120cb106744c5162fc21eb505d587eac12e6177306cd8292c18c609390fcc4f11612a629850b398396c3f260be30fa985d6c7f0b0c7306a5827626f0b2c01068a49e163ffe17eb070d8266c10b60e5b115885e4c2f3a08ad06494a616169609d898c2c200413ba09530fff882e43f52086906348345c2e2e0a37049b82e3c129e0dcf0be7820bc125e0d01044082ea457721f9310828b744460b175b0fad831cc2ce61e9b06f98232c456224b89082c342412a60aa317dc831cc2de6080b06a582cac14f22c791abc82f4c3ea61f5b056d859cc2ee608cb0f858abe415ca3c010b9285e4418a20a3107248252419760c0906ed825c47df30c7b0fbd829241cba0dd10b944abe61a120dc505d28209471021689046885f243f920c310604832ec15761f3106ed85f6c18f60b7b052482d44153a0bc89abcc342412a609d905d287f4c64f21f53060487d6c2ce60df3046589ee264f30d0906a4831441bb12c798432822a459a20b0b0b39837cc11960cd11c404bee612a637b98bad8b7424f7338810fe48334257730953052d8396c12b60c730b39825cc1a16175b05a587cac59a21f5305118aae4174a09d8955cc309415c932b9868483294174a168905a4838ca49730d090b9c82ce418520cd0905cc20041a122ca9111c832441522089706eb8e7c47a730ca3191c8d4e613ba09530bc987e4c140617390fa58232c18e6167316d487d6c66a1323996ec8254a4473080106848254c60b216e1192c898a462b237910498834c43e120b371ae88328c18120865176c8b76614b6095b0639825cc2eb60d9b10ecc318c7db30a230fa94bb6613ba1fff0bc987e4c2e260a03060189d6418e609f30fa5821ac12d60a1b045c829d4173a31d1066849d6612a61e9b16d488ac417a61f530fad859cc1be608cb0668822e262b309530439879cc18e60973052d8b6a411b62b50992cc277412a60b630f7b87e4c6f220a5b0639821ca60b309dd04a9892646732262905b187bdc6d321f9299ccc20041a1209dd071e8c66412620b3714cccd7441411319984ee8f2642ffa17931b4cc296c16b60c730bb98342c121634989e4cce34443a23499966883822493308010684827741a6237e91314883a442320c730405826ac14b617930fc985ff4180638d10f5a8b3442d9a0908908cc254c10e60d0b0bad8b34444d221d104848ad441a12095304ad825cc3e560ab10b44820a415ca0c330fa94dfa6100209dd04a982d8c1c7a086f0fc98296c12b60d5b05ad831cc12e60d730bb9821cc1a160aab06cd85eac12162cd1115882424156222410bb8835c43faa39d09074c342412a6262918d48b6a418e6087306858b34444d20c6310e88366c1736090904b9835cc12b608ab055887e4c2d121fd31934c20a415c9226984008342413ba1ffd0bfe85e4c1ab60b5b06b985dcc2f56090b0f5a824242f8233a9855888ea62f020d710b444b6a613ba1e9b052d8318c535317fd0bc94c6a613ba095311548318c2ffa17931d54c7d4c14b632a9863985d6a455309531e54cf2243d352ca986848277412a608c3066185b0c15ae08f70bd78318c3d36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x895041f8e04c64260be314714a84e104a0ae49909c2f8c582522138b448329415c92c1386848fb8c12a52413871185e3270270d0904a987e4c14b60e5b04ad8e00c18e6167304b98342c2eb609eb0f9582ac42d120ca5057287d4c5cca09529f71cbcd418e6080b052d838242f261f53056d85dcc3e16168905b88e38e2ee222229471cf22461c7080b17c84838e13ba0bdd0bee87f74107a0c3d1d3e8ba4457220e09048489a8c44c608f10fb88bc8c74461f93052d8396c18e616730bad87b6c46a122638400834242f023ec3044885a443fc609530fff87e4c14b60e5b04ad831cc2ce60973048d85d6c1cd6176b06cd8bb043ea617c3063182a8c2f1a0a1d047a49a8e13ba1fff0b3e831f45b7a1f9304ad825cc2ed60d9b063182a8c10aa17950bc64bc8e1002170106b88e30a764709db0fed8376c10761ea706f38b1026a472e91070482424116238c305b885dc4104626229b11ceaa43f25262394118e88e1bc627c30bc98888e12a61f53064987d6c2ce6085a9c11c28d42f692823840087e4c67860b5b05e085dcc5b0527c3852d831cc2eb629b099e1c7e4c12fa0e5b0b398226a6b871fff072682934157d29c38fff8315c2e9a08d69f61c34246b063ac305448ec0a75873f430f58820047bba17809e61c30c4702a0bc69a61cf90415b924c39d9e831b271870d09109885a2261870b8d0fe18d10a7e87080106848e10c2f023d430444822a45d2209089ea1c342412a63d11052d82d6c18e6177304f982e2c3e960aab04858242414120e6506548ae0c198a3d889a21c36d472c209629c21c21cc14e60c730b398202c13560a5b0b558e40c14112b8385ad8fa0c2ee6086516c1c242c1211358386c688ac472c20db494c1c34e416720aa306684fa0e12b60d5b05ad825cc1ae6177306cd8312c2f56090b115887ad414120cd10fea8e2047fba0cf1044c85da477c13b038400834245722213117488b2c411220a9118814e40e3d6a37110bc94c40e4c5a09530bad8a6c461e21f529301ca80c6a723fb09501c254c518222039e1087d4a78071f4b048d8a3043e712403863987a6a70070a5b05ad831cc2ee60d0b04858c1f26ffb080104ee8abf42f8221bd0639821cc3e96091b0bc08a304157a0d19177e881f479312efd86848254c3e8a0cc5059c4abf61a1209531b3e85d143e8a0cc50b84822245a1a3dcd063985bcc1016098b0fc58352c13561e9b052d82824456217930fc98ce3419461fa3129e826d43e5a27c09b3ecb0241946387c9d3ec20041a1209810498834c4191208f70f7b8a66270fb38d110e88c1f659a20908903ec2fc47d7a0a5b04ad831cc12e60d0b108c8366c44d20c6296dec27742cfa0c7d1cdec7e4c7022096298dec31cc437b0a5b1f5ec5b343f252ebd9476895d26d7b1fe3121e49af618023f21041d87f6c118209510518832ec3d760ddb051d87b9c174e37209f9ec5f6c3f752f3d8618828c41ba22ab09d9ec20ec2e4d2b3d8f6882302667b09dd055a859f451820e629a9ec7e542f01253d84ee82af412360d1b0639859cc10160a5b042d85e4c3f2616cd05048f0f63ee2343c961ec324c2f25343d84788324a487b1f93072d859cc13d61ecc901ec7f8c12f93fdd84008224c3e5a0e0905048219417823e611c404f7764c5a087296eec277461ba16e11bc8821cc14e60b730639859cc2ee61e9b052d837cc11961f1b115885e4c19a20abd14608280c2e7130dd84ee8aa74641a08650f928a174543a1673068d82af45182265d0f5a8300c1c0616d50bc98296c18e609f30fa5892e24cbb09ab0bd5831cc1ae60bf307058356c1c1217930b8982bc250bb080104ee8a6743d6a09ab0bd5831cc1ae61f4b048d8382c157a28c10704834643d42173894cec200413ba0bd50bd082af41c12091b1d4ec31cc10152a9d84008a07410ca1f25198e8fc7412360c730405826ac7ba20e089f8ec2774157a28c105ea8318c72c21eb4998ec2774543a1673068d82af451822da90631831cc1b360bf304b98282c1756095b160e4a8762fe60c0b06d58396c583b0e090f5a85e4c3e5a0af0940ec200413ba2d0d06398202c3f1609ab0f4d8296c5b521eb5115885e4c157a0d1b0f8d859cc2ee60df30bc58232c16e6278d13e0833442f0208930f96834e41412089905e08216251db080106848277412a617450fa282314198a0997055b8393c2e3e0c5f06af85c24111208af17a68f7345b5a2d0d06398202c13561e9b052d8b6a445621793055e8346c3e3616730bb98232c2d560b731bc887ad44f1a1fd50f9685e047b5b1eb105044b6b613ba0bdd15168bab41bc237911362821ca7d5b3d210b5d4bab61002362d1e888296c1cb6095b06ad82d6c18e6167304b9835cc2ee6087304f982e2c1556089b06cd85eac12161781115887ad419a21fd5069c87f8c12fa0bc10bb48282419e208989b16c7d2c4c5b0c731d16c296c7a212a2d8b7089f343e960ccb0639825cc13560a5b05158316c3d6a179306ea8e484192527cd93c687ad42f560d7306ad8f4427b9b17950400827745a1a0c73040587a6c14b62da904b187e4c157a0ab5068d87c6c2ce61773046582dcc3f2a17810b66828243d420ba1069c4bd361002082319068b43418e616f304058262c3f160d4b04d587a6c14b622b10bc987e4c671a0ca3146087e8c1a361f1b0b3985dcc119616ab05b98de44136a278d0bc087f542f821f2d050449e3610020da10fd0834e2671b080104ee8398c156a268d055e8fec41a36167306f98232c19a209a1059c49a36100209dd0b8987c4c14061f99059c8232c1996167304b9829cc3fe62b0d05008314478020c1306744ac3610021781057885f0414112d0d84ee827cc3e96091b055e8a3043e720b39068c8280c19a217931c0888ac2641b09dd1afa831cc10e61f4b048d8de4467ea0abd146087ad4167217ab0501835cc1ab6179299fac2774157a28c1070182ce26beb080104ee826ac3d360a5b115885e4c3f26087d17ba8300c157a0d1b0f8d859cc2ee60df305b98de441b6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0a9dfdc20ec10cd2bfb86a98276c3fb60ddb041d85f9c1bce25929cfdc2e0c157929fb86b88382263f7083b06f3487ee14ba0adc9f7dc379c13a60da71e1549bee3ce617809d7dce30412a52afb85c68388c132a34429e7dc254c197609fb17bd493ee1ae217809c7dc36d456220908987dc35cc1c1520fb847887ac47b812f7b851885d642f22213a9dbdc292413a20c3099bdc28c46dca0df49ebdc2ac418112d7b84a987d4c1446327a9cbdc34242eb60adb063985dcc11161f0b0b448b34415620cc8993dc2f8c4065227b85a8837d278f717a304ba8388c2e4631a90f99884c4718609e3166885dc43f260a5b0514831cc151523bb92c085ed45b77083b0fa34d6ee1bc216e11bc88c5644e2531bb84f082b844e2631590bc04daee14920c7b06ed832ec17a20c30915dc261c2f0e1f8706ed828ec12760c7b0f5d85e9c7d013f3b97d585aba5e770b8d1d6d4dcee55c216dc939dc288c6bb53b3b86a98394c14a60d3304598274a5a770c7304b985d6c1b36293b8fa98288c12c5213b85b48a2027c77097304ad85e4a6c77093b0633498ee18e60d4a9d1dcab6c11812a3b86008276c18f63c3b8460829441491343b860082f6c190e08c107108288417f13fdb8f68830c25fb7167b067d8858414913bdb853c830c257b70d5305e482b74164a266096edc23542e4135db86a98374c17c60c2504e9838cc7db70a5d060e82b726db7169d04e949b6e6c1609dc9d6dc388c12c52adb84ed87f6c1bb6083b065d8bc0269b70c9d04e94936e13ba095304618330c18c520db84ee87ffc17ba33eb10ad831f45b7a167d0fc98256c12e6176b06cd8318c154608550bc64856e1002369b1e888296c1cb6095b06ad82d6c18e6167304b9835cc2ee6087304f982e2c3e9608eb04f587cac1896090b0bc08a60c15ca219b044c8f6b417e20cf10fa687f8c1799219b8bb4821627d37085904b98212a6d370823154d8d8b44f192a9b9a4d8258c1b36097304ad8f4426937221b1b0d8e8b418e61fe30fc98256c12e60d9b063182a8c5a3608eb0fa68224c3ddd2d1b8fff85e4c14b60c73047582fac14361f4d0bce85ab26c37306b04788232c3e9a167306754886e3fc61fff0fc98396c12b6167304b982d2c2ed60d9b063182a8c2f1a36bd0bba82f6267d72deb04ee831f47b992deb95168fb0a6bd70801070482424787a23d098f5c2d6c2ee6090a9f75c219c2f792eeb8409823a4678526eb861a85ef275d7256104b14abae2eb22e1106a185ef279d71eed05aa85ed269d73b81052d493ae14760ba69c75c2d1c2f6928eb86ee82bb42e22083512c0820ec3e8e08670bda821d42efa17bc9eb5c7ffc1b36179b04b985dcc17561f6b1d35485ae153a21e09f35c7e7415da083512618960274d71eb50bc64a9ae18021ee706f38376c10760cbb0fed828c450d7095104604c1ae10020ba10f508e2025f57080106848277412a63bcb04328d0ac46561e8104488324415220ad71e558daac10fa17c31b114daae12a63c0306398296c3f260bd313014f2ae7e563c03063987a6c14b60c630fc982f8c54053f2b84a98e8b418e6175b0fa98a6c441e1332b852185ef246572cd1068587c2c18e617730f4d8296c15b61f9304ee8254c745608c319a84e8ae13ba095306318330c5ba13c2b852e85b7258570ddb0f734d0ae100209dd0434831a41a2e0881163c8b3441546322105854ef2e100209dd12e58340411020c3d069e8ecca4b9709dd04a98c92c6a9620cb14258330c2d8617dd051e8318c6de61e9b06cd831cc12e60a0b07048242411623a729065c20041a120c91054882b5c1c02170110718eccc194624111a9c4d52e10020d0904ee8254c1186284b064882a441c02170110718f4e47665324b8400827742e2a0b010640820f4127a2a929425c34246ba20e0904848f22c11620cb104a48352441c636f306518c62c61c60c731cc5c254c5317175b1f6c4c62e5b520c6306398266c1b36167304b98362c74220ce910454f22e12a6340b19058ec2c63261f5305f1891ca4117091b146085f6418c6270b95c082d2a76170801068482774184a3ea518d48c5242d122f2305b885dc42f0217c113118d82e54060abd06318900c1235320b8b6c8f02a44170cf90fc94f02e12a631931f6c4d02e4de627f318c98bfcc18e63a730be18bcd25fe70953052d8ad424fe7080104ee8254c18662f3506398296c3f26087d150187ac46de631591a9c87a842f0136f399d989c4a4de708010684827745ae63ea50b44835c416e2177113b9831cc10e63a730bc082f742f82352293b9c254c14b62da90bc987e4c3fa6222296b9c254c63261f5312398378c74e60c7305958b6a415ca0ca51c614e9ce1a120d0b0fa58246c2d1228c106528d8a248e71f93052d8396c12b60c730b39825cc1a161edb0f958cae415c933b384008277412a6088106408f2cc11860cc3063187a6c1b360c7304b987e6c1416095b07048f0f42f253cb384ee82af46ba2091b068d8382418e61673047887dc414b6085b161e4ecce100209dd1ee985c545c66080104ee85a0415ae0abd1ae88246c637a09089719c200413ba27130434831a4105e255304a982ac4700609090fc98202c18e637b89019c254c3f260a5b072d831cc2ce6175b0f6d838cc3ea53dd384008342413ba2a930fd4821a418d20d1704178954c46a62cd306398202c1a96090904a48f00259a709530bad87d4c17c61f9305588e00a41a7088706438376c2fb60c7b0f738361c5482378491a9c342412a60d4905128ca224aa70d09162987e4c14b60b5b063985dcc1a161f4b048585a241c120ca50fe4834e258a7095305f18e64c174a3c8906848254c10160e090fa987d6c15b616730bb98232c3e160d390fe485a224b271f3304e94e64e12a61f5318c9c34242eb60adb063985dcc16561f0b11094aa4e100209dd04a98dc4c3d020ad7055e8e24e12360b1b0639825cc14b608db18384dc4e5226271384008277412a6178104398ae4418e608c3066187a6c18c5291384008277412a6) (ReplayFast.packedGroup 6 0xdc507268c5bc3f1e092517d08e23a62df3657179a8e64c18e60cb106e582be274df0e4d06848a6bc159e3ce1052485f2476c216890b6e820942f4e348f049d8288c3f0e2f35068a831cc2e4a0b2b05724b6be441e372f05a68e6be159e29af84a98eabc1c460c251e548258a6d5f267706ee49abe780e3aaf87118d23a555f0d530b7285a943d4a0a49063d825ec1bb6093b0bf382f9c13a60dd31bab4dcbe180231cf18ab820ec3fb60bfb131785a9414920c7b06ed832ec18620a310b68832e4474e08c09317c3004541e354f071283714691e0a23071182b3c6f9e0ddb065d880be18620a310b688a1aa6f9f0953063d8201c1a0e0a49046c827443d721f530f918e73e2eb6240307314c73e171e2fab1eeb8b344541e09531dc78d53c2e4a374f0be48292418f60ddb065d830c4146208d10bc88ff5c1a71374f868485a2412a608251a4782b9414463c8905954d53e18020ddd068a8834c130e0b870bc38376c10760a3b04ed831ec3f4e0bfb0f5d8292418620a310568823041c420a21170885d64180a0b7d0bde4ee3e1a12095306a9837142dca09251a478288c73260b091a7b8aee4711e1f530bc9832ec460a0b1306ed87c8c3dce0817112b4d23e12c6270b04ec4e23e12a60a310bc887b641a960b4b0639859cc2eb6099b149d4cc3e16fa17f89187c342414b638030639832c4618d390f84a987d4c2eb61f5b0639859cc16560d2b055282b92541f27370fc74c83e62ee0ddc9107c7a3458ee0b8f17d58f9dc149217c911bb82b3c1aa634f7045a8baf41ba20e5d0618832ec2d761ebb06ed820ec14760bc70f738229c174e31b7056e85fb4193a0cf504e982234134a09ad11624d3de1a1223370b448209476ee09730ba58236c3db21f4916bd4edde19e6084b0bcc8204246ef0d09119b85a2410a20e1d04128e5ec5af5317785fd8219c55d53e77863d8376c19763a76933bc2ba462cd3a778618828c411a217911d1b4f1de3da2286a963bcc55c10761fdb1d5b8daec1aa617c90b5282744416e0c31065d8376c100e0d070f73823643d722ee704928368c13a531b78f768233c171a0acf072e85c7415b93ab7925b832ec1bb60c7b052485f247dae20b6925bc3004186224670b6882302416f16a504e8834545cce0c30939bc304c13623796959bc254c2d4621d8919bc254c1a161f0b063985dcc14b60adb18384c4de18f6097b06ed824ec3d4e0be719eb4e8de12a62037069c82e943db20d4b05a5831cc2ce6175b072d8c1c2406f09531febc7d2c11960c730b398352c3eb6288099ebcdcec1aa523d786928274a7baf0953068588a5c18e639d78f4d8296c12c60bd30fc94fb5e1c4a2ee6976bc379c6db63f20936bc276c3fb60ddb041d8261c7e422cd786e48345269af2b5104b14935e16f60bc89c6bc254c2e4a0c4f0442830ac5eaf167318984dd5e5e6a0c730f4d8296c12c61f9305e18278c3e65355785a58ae0412c539578b928e05c189d31578b5d859ec76f53e5784a98304c6c4536578bf18965c772e1f92952bc20ac4bc22b66912bc274c78af0a5d0b594b15e3dce0de705f38376c1076093b065d87f6c12f633969bcbc7e4c13f23b97872d859cc179533978600830c4146216d104e88f0ea4b2f0c450bf187f142df1319784a987d2c2eb638810fa9823441ba6389717d0830c2452f344904a94f25e2ea20a30964bc7c94189d34978f5d893ac3db9389784a98354c3e96175b1c4082ce411a21f230fa9839341ba60c31065d87aec1bb60a3b056382f1c3dce0ba704e982974151a0add054e879d2542f0a49190bc30041c9a0c31051887b4414a208c09c0bcad9c112620c7052d4805e56ce0c4e9ff3c254c14b60c7314c549f9e13ba0bcd04c985e54502123e7860982f143df12de78bfe82af26bcf1f531e1082af273cf09530f4d8a8941b3521e78511838ca7dcf08030f8c4bb9e10020d0904ee87ea414d20a37072787e3c188a0c130fc98296c1cb60c730b398342c1796168906d8827e276cf0c130fc94ad9e3f0a08930bc948d9e18621eb91390832ea6acf16dd068a85e9c12761f8698b3cb8442eb23a67041c4b99e2f0e0a3b0f5d4999e11260aac9d33c35f42f792a67849485b7264cf0ddd0bda82c0c18e92c6798ac8ae4268cf0d99052c4919e1ca20a309c33c354c18f60a7b06ed85f6c130e1ea70f43834542dba0ab306d248e9e1c420a589ed3c276c3fb60ddb041d832ec2cf60a3106a8829227d4f0d530fed8ec8c1076085d0b3d8379c7e4236db05244b29e637608009a53c200417c23cc69c53c5e4c14b60c730565820ac2cf20c849b93c342412a6174506d982b92664f0cf104498382463d617929a93c2d1c3e8e08c706ed820ec14761fa70f738369c2dce37869d13c2dc4114a08849913c342c2e160c7304b987e2c16363987042c4a09e144609d89813c200410e61781048c87dc47c8d27c7846d8ebea778f09fb05fd85fec1bb6083b051d87b9c1b4e3f210b738fd1a638f09dd05fe87c627d8f3de1042c4bb1e1bba0e3b17a3824ec1c860843063385ef2798f1ee10bc04b31e1002178104088e31e10e60c730fb94c31e1a1616889063ca78419093f479d9d85b725e8f09db0fed8ec8c1bb6083b06738379c76763f2096a3c20043ee20b710bc08f70410e60ca917c34f91e1596082b0b3c822124c8f09190bc04e91e10020d1b0b8d87c6c2ce60d730bb9830ac13960b730bc0859e43ee2088497c3c31cc61c5378786ee837b43dba16dd1d9d88e1e10860e430bde4b61e1c1209090bb8883ea730f09dd04c18e7ea630f0d09048d82c6c18e60973040585c2c660d2a8784a98246c16360c7304b987a6c11b63ed913104a21e3d621f951c7d4821e1a2a09870bc38376c14762a3b0f5d828c2660f1689166885dc41c112d0786258c3ec1c1125078400836d4136a26070fca8375447012e07863e87ff41579260784ee836d4136a179504ea82af2780f1f8d05674b01e18020ddd0734825a414b1280784ca8abec1b6a3afb1954826aa6ff71f9d0f7849fee4806)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x601184008296c16b60c730bb982e2c121671e10f8c59f86100209dd050187c14157a091b068d831cc2ce6080b0bc59b782bbc3094505375b7863e320aa107045d78610020a5b05ad831cc2ee60b8b048585c64e3c30aa105d083822c3c309531e448372afdc30801068494b841b020b31047b9ab84e5c208b734708c102d5c33657397052b866f2e72e184a285cdaa5c308012db087a0415ae16973a7093386128a0a96ba70da384c60217e30fe298182f1c3086505f887a12d1c309dd0bad8236c18e60973052d82c6c3f267c410bc953d86d7820800bbb0c277412a60bd306f18b79c18c55b6184ee8254c128a7d212ed09858414de0d6f0b3c82b2c3d9609cb0639825cc1ae60a5b046d85c6c3f2617930f898fa42c2c30d092dd08b34484c2177905bc85f143f261689052d82d6c18e6177305658242c3cf2626185b88302284c309533c30879e415961ecb0639825cc14b608db3ed05e18612a64fa1063985d6c3ea617e33030c7e4c1cb6167305e59be8613620df8a7d0c202c14b61f930bc9823e4120a0c08add0c254c1a161f0b063985dcc14b60adb3ed0cca543f255da184ee8254c2e7a08c306618387c19de41a128d087d9459a227fb063154686b54209052f505068614ca1779189257a8613620c090605859cc17960c1306fc51a867d4e0c5d1d9156a8610020d090bc98296c1cb6095b0639859cc12e608730685820ac19160d9b126d8218c3f4a0a650f4687a1412e20b710fb8833c42d12230f0bc0879fc1c920cb105608de44199216bf060e82bb43dba1ea72190c376c7df17d21aae087d943f4a0a65329089cdc19dd65218400827744e6e0a6f06b78e29c3e267c210fc98296c16b60c730bb9821cc12361f9b179a8f91c12160abd1e1e85f0c6786178104e085f0412117c2184ee94f0488420c733a10c246c5e6a0de3055e5108610020d0904ee8254c1016088b0ff182af41a360b1b1d23859cc12e60c2b046d8e89c3ea616890be99af0611620cc9056082422a78309dd04a985c2c3e1609730bb982c6c15b63e90aae0d7b0449b60e1f067787a6c13360c730b3995204179617c5065882be2bd83080104ee8254cb6820c7304398342c1056091b0bad8b3443ea6365705378213c16de0d6f2a4082894ce820abd06fe87c4c2f26168505ad833c43ee217730fb785e04121608b104848de442ede174d147559d061bc617c3048e880cab683080b06e582cac3d360a5b0fc985e4c16260be306848254c3ea61f5b046d82b6c2ce609730bb9830ac3ce61ecb058d87c2c59a27241202085a24d4820a6f282085f1419622a0105725a90654261f2536205c90613ba1f4f04278293cf88308130f8982af2d8830d09202085a24a0821f13342082b942e0a3d7ab420c277486020d6f13e854106721e17c505375010613ba3a2705f7837bc14de0813055e837f42ffa171307318207c3d1a5d8105728cfbc6f2228eb0bf75760619f20c090484825c419c237911f3585fbaf303080104ee85ea410d20c6905348345c146e174f04178340411020d3d24408392499025a80bd40c5a743e655a8186849ca0412a54a818fce82b72e5031f530fad82b6c2ce61773061587c2c6fdd4c818627893c4a9030d090685820ac744e1688ac40c261cd103328138405220617725f00b840cb8841801508186a982e1c1bce23d7068a57c0612a666013b0094c041cca1f53056d825142ee60c4f0fc787c2c86015301ac8098c063ea60952a180c34242f8a2f350b44831cc16e2080b052d8882c181179018be285a22b2030d090bad87d6c15b60c730b3985dcc1b960c2b0f8582514403d76019b2b95806128a1f8eb300c254c6dfe0b8f17d5833845b5e48011db787a34a8020ba50fe987e4c14b60c7318cb5500660220e5b0b3982d2c504d580184e9826941a294801914b8bcd459a20c7305958edbc3d1a3bff164b82b9277ff095305d287d4c3eb608db0b39825cc1196388104688eddc18620b8d10f082b3a6dff0c39195f8b6bc19c22b7f04a987d4c2eb61f5b056d831cc2ce6177304058296c18561f0b0bc98b34460bd2b7f9cbf8ef7c5fbe0c7306858b3446b7e28269cbfc254c58fe0c330fe987e4c14b60c731cf382a6c18c616a306c685c44119d2c7f9c3f8b34449e20d0a9c3fc342417c61f93052d8256c16b638030639825cc2ee60ab1068587cac12163aee9adfc34241a960b4b0639859cc12560c0b0b958396c1c120ae51bef85e4a657f23df06e9880fc74c22fa1041d87f6c1446223f109f82b3c65de0dc504ec8352c16960c730b3982a6c2eb6099b159b83634119e17111fb7484fe18020b8d046782f4410620c310410828441181223f9def8258c1b36097304ad87e4c12a60bd31a47480fe3d1a3bdf12f74bf7e73ae09529befc5c1410520aa49defc254c18661fd31cde48f7e5d3e0dc513cf87a344dde0d0904a98296c3f26179304f182c4c3ea61f5b056d859cc2ee60c2b042d87c2c6ebe0d1504c38376c18f60a490be48fd526ebf0d090b528e55c555e38d7052487b3c19260b5d04b8831ec14f6167b1d138376c2fb6083b0b448221c164e1f07061385f143f5a09790fc7823343f9a1ff8982fc342461c60e090b448e89c71c5279f84a98cbbc159e2f35063987a6c3ea61f5b0b3985a6c5dde098d0b518fa7e1c460c62974fc254c723e2c491af78342465de0acf138f8bcd418e6080b05958296c1c120ae50bc9820a42e0a390e938fc338473de0b8d1dbb88aec12e60d150f9585c9415c9391f84a98d7bc452e2cd11e448d87a5c3f3e410b6e4d87e1a12095304058372c16560ae50fa987d6c2ce60c2b19f78338477de201f8fc782be4196237ef8b448e89c189d3bef84928be845edd33ef86848c38c1c1208290b444d7be3d1a26ae92f7c288c691d39ef9d30820ec3fb634ef19778e6ba5ddf0e2311548258a4ddf0c73179a4ebbe2d12326907044cbbe79c20a490b528ed846acd34ef86e28a83c124a2fa11d5782b3c7edf202f06004bdbe1a961ed90bc8828c276df0b8f1eeb8b34474de) (ReplayFast.packedGroup 6 0x3e80b094c27741b061e83055e578a6e2620836b714c304c17254e2986ed827ec580d562984a987ffcda923e5706e987f142fc61f93052d8396c12b60b5b0639859cc12e6177304398342c17960cab04f585dac1b36090b2c4487fd4db926bc904078225c59a25ec91bc885e345f02096304199a722d7930bd10618832ec1bb60bc70f738205c580272c8b6e4c308c143a2032bae4c33c4181155c9851182f6413b21f69169083142d393080104d8837e42f9a1ec1062a5072612e6170b166857b2610023803070488c3c2d6224fab364c7a9c174e0ddb051d831ec3d763396b964c354c13a60a5d0f529f3261b46309121785b3268e922f35063987a6c14b60c630fc982f0c13c65f48a464c354c2d3a1733105b8292281930a5d06d182a32be930b253d405bd262fda1fb115ed5dd262d76315705a8828c28e9309dd04a987d4c2eb608db0639825cc14b60b1b16f385e4aba9309f104705b5266ba22c672aa45d526143a0e32aaa4c2e64f4921f9705db82c3cd2933e570fe285f8c3f260a5b072d8256c18e6167304b988cdc15960bcb0f959ce22f49308013ac482a04162e0e010b808385c5f563e5706a98374c2fc61f93052d8396c12b60d5b0639859cc12e60d73048d85d6c13d60d9b05798d70410220ab53b789d824580209d3052e82b74183a2fe0b9c4c342459a20ae50f92832943cf21689065887be2eb131ff52844822d49d124d0915019862476cd49898f6e85b743e3a2660b0c4c7ffc12b609730bb58366cb4114e898fff87f142fc61f93052d8396c12b60c730b39825cc1236175b0f6d85dac1b362ec10bc68308c18c60e33146082dd45dd5588984008342412620b310f7c5422610020d093984824c41a620b31041b830241cca6b090bf19ec263f263b970f7c5ac26c3c24b09860987be2e61343090ffb9dfc4199d4309bb788b004ec1255091f2b5342612a608131b11554261aa60dd30fe285f8c13a61f93052e8296c1cb60add0639859cc183a1edb1cc5838caec130ba73804828ec3da27a098f5d830c2b4130c6312098398a94130bfb28f8820ec1ba216bb06185f0261aa60dd30fe285f8c13a61f93052e8396c15ba1673060e87b6c43cd70098f5382e9c1bb60a3b0f5d830c414620dd1151d5dfc66f222faaabf8c7b24692e0a30a3f8c3114bbe17bf186ee85e8c2f7a17430fd38376c14cd63f186008254416a23a3aaef8c277412a608c3066185afc1b66178306098c492b3e309531501822e45eae08caa8f8c27ec17f60ddb041d8276c18f616bb150b5dbc63dce0de705f38376c1076093b065d87f6c12f652f186188c85c4e0142f185e88354cdee20c310fce832ec3d760ddb051d82f1c3dce081705d385a34580209d30b6e87ab43d4a16b2b7b8c354c17a20c31065d8376c11ce1ee7040b82a4c580209d30f528f15ac6e30d0904a987ffc3e8a1709044482aa46e4d557186848254c118a1e78bcb8c2f8c1799597184ee8242c43a217730bfe82d6c2f25417184008277412a61ee53f7092ac42f2e0db7041f83204127a647116688342c3e160c730bb98296c15b61f930fa985f8c128a0d6eb238c37bcfd6257b10fc98296c12b60c7304b982e2c3e560b990f8c825143e4a643106b755ec6173273b0b3d8cfdbc157621e10bed82a7416a224d6b9d8c25141ade17e328d887c94cb62179304ad825cc3e566430b2d8c254c3e0a1f530bad831cc10160b2b3808546c612a61f1917ab85e2afd63095306dc85ee43e3260110bc5825143f26167306b787d6c65294ab184ee92b443f260a5b072d8256c16b60c730b39825cc2ee60873068582e2c159608eb048d85d6c179609eb044d87cac1b36090b259882b5c11ee0a3d126d8b3441b7217b9300852cc6dc627e313898879e4ba6216972698574c61b7217b93af0534c6100249312ef09d7846f2e16b1142582a842f014931aca89ad42e26308010684824c41a620c08bf18c22dc2d2e2cd0b718d1b44d7a20b192c18968c41cca70311668568c610020d09261885e04ffa216c106048341416e23f550572530c612a64ce1221887d4ac8630bc50572510c669020a051b2b560c63eca0a6528189c0c6df424ce0a818c20042f0277d13fe8c342470060e0904588b092efa308010b608270418120cf10fa682f32d7a309dd055e9f7441b7217b90fb298042fba3080104a982e64e3a22cd13008824644e26284b04e0825f42f861f52b8e8c200412a61701267087c643e4a2fab0fa98d2043f8a1ff106fc51b4610020d09049882cc495c14ad184a982ee4852258d1047b822dc14322dd104ee8236c12e60b1b13e85134610160c7327485634610026e513fa88936ced220d9b05508fa6afea308010b4b96544d6a22cd10b858c89c12e60aa104f089bead6a3080121a882a8417422d07042c50d469aa20c730fc58b29c79014d518400821cc17161781064c827844b95595184008277414063159070c85e4c2f020d5b04f08fb1adca30c19050c9da4410020d093a2883994195208a92748831cc3f163c8104f08f70411220a9106a587b62e8a3080106848277412a65391044882a44ef221793058293a4418e60b2b05728e8b43fa635e6bbc8c277414b60e5b0639859cc12360b4b055e821f41bb153918400996442f260a5b06ad831cc1ae60873062594a42cb23080104a987c14160a4e9106398202c16560e090572827843fa621490bc053a46e84209dcbb48c200415ae24db0f4d8366c18e6097304398212ca523178104f08f20285230c13267097784e5c2549104a2833baa92309dd28488b3441a160c73052d85e4c140653c0a848c200413ba6d11050187c14f62235d1048c8972c4e2616c106045ec461002095333f08378c3ea63a490fad82a842ce6178b0f8c5b44613ba09530bc98296c1cb6095b05ad831cc2ce609730bb9821cc1a160acb0415823ac2eb609eb0f958366c12161679310887c943ea6601105e98200c18c5621184008342415ca0a850fb882dc419e217810b4487d341a9208c9048482704139970118572833e41811)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9530ba28231496120e6eb602c229415094c058600830ec2ff608c10f4c82d62f00b0bfb04339dfe2d00b0d1504c382e1c1bb6083b0fd393fe2fff30d530559832cc2d194ff985fd9dfe615ce57f986ee8d104eaf20a5305ac8320c2f794bf98bf18204caad153f984aa82302c7f30d0904a985d14118a0e6f06099ec22ebf30d431995557e615aa17b4b2fcc284cea9145f98574838942ff159f98b4482294690149f984e9938a43dcd51f98b4e831347e4141f985f482302fdf308b52e3c57be668820b58b77cc32ecb9520ddb0fd38d102cdf317330f4e51be61bba09db071d8376c12760ce7063388e1c14a542f98ba689602f9f30d4d1e4b573e615ce5f7904218294ae9f30d090fe28d20414260e05045287be41b621688b87cc20041a1209310b989a5e2fef317133aec57de61bba0867057385ef414a60b7d062951de61bba08350fce85ed410ea16dd0bbe87a9c2f7a7d7986ed87e9abaf30a3504605b5e6130a17a50b425d5e61bba63a91a2087bf41ca579798fce93ba2b2f3178504425a5e612a661792b3c929e4aad1617984ee8258c3d360c73048d82af4ccf256798fc2822daccf309dd04a982f74aad24b29253cc2f4c10661f93072d859cc13d60dccae3cc2774e0f20e5f06d9921e4ebb20bdd243c955a414464b28a43cc7e1413dd707984008342413ba4139044882a4415ae16d705eb838042e020db3385c82f74ab72096304cd8366c2ce6097305a58256ceb720c6505ec5d6e660225568aadcc254cb9727ab92ab48374c18460bd317ef8395c3f260c7305a68256c1236175b04b98366c5d826bc9044b5eae618ca0e450522831143fc208f30b398362c16966b38ae5cc2774a5324e9926748398c136a0d9b0601825cc12b661390bc95c2e613ba5339259c82af412360c7304c58352c3d360e63311c83194148a0c45359cc33a43db14b39a57485e5468855339a69c8258c1b36097306799c4e4ebb14d39841182774157a091b063987dcc3d360e63311c9c4e61c8a0a450ff0584e61c8a0e16a09cd5764147e0db3321c908e4c072082304ee82af412360c730f4d8398c17de1f85311ccbf7c8e914239af4c8277412c634430f4d831cc12363fe0b21cc277417ba4839374c9c7a48dd14839b01c82fbc3f0a4198b01cdc7a412c61e9b04cd8366c18e6167304b98342c1516086b04758286c12360c9b0bad827ac11361edb05d58256ce4314dd9861187d4aebb37e6932b45576613ba0953382c87d0c11860cc3056185b0c145e0bff051e8298c1b661e9b04cd8366c18e6167304b9821cc13e60b8b0fa582b2c10560aab05a58212c1756095b23f8833bc2cf2455906da826d4dab20801072696d64ceb25f5906d087e842e715f59840085e0449721fc11e4082262ceb31f8515b387c94bab15b598bd79af24124a53290b928387c3f0a2b672eacce4843fa96d59840087b546a79755984c987e4c3f0a0c92a2acc2004694e6e5920ac85a842f020ac10f608376282b308010b5a82704d0d16e5987269d824f8b217af35e482f4418620cbb06ed8387c18f62b67246492a043cfd7c598400911642d6a09c10bc08228415421738a22cc20042d421fd5125c8ad9c113170598400827741b664d192f4c88a542eb608db0639825cc13561eeb0f4d8296c3ce60aeb058d8398c6f227199055e9f9a418fa087d0fc285ad4132616a124f485e04e8d216c113f35c66613ba17fd1a0885e4a83330a232ab45fa66ec121edcaf4cd2ba4dd3352992a4c53a6613ba09530ffe85ff4136a1f530bd582f4c1ae60d5b04c954a662eb608db0639825cc13561e9b058d93ea41cc5549984ee8254cbe3209b504d585eac99d20c7306b98246c1ab64819055e57c66100209dd2d8c82f543ffa4ce92b748d4f41b695b1984ee82af412360c7304d58296c4a0e630117ef87e14b4d14d1984ee9c7a412c61e9b04cd8366c18e6167304b98342c1516086b04758286c12360c9b0bad827ac11361edb05d58256ce4320db523748ff82e433080104ee8254cc7d216b504ca87e542f2a0a750bc082af411420ca1055098064903317fd0fa982f8c1325601986848254c3ffe0903343485c4c3ea64b2906ce82f8c16ca17a50632838cc1452091d0b4458fa6100209dd04a9832d42d4217810b6087b04407a0abd04ea87d34f2e21f52a4f4c2cb43e9971e98439879cc18e609730f4d89f1c12c56ee997f282b729dd30e4d3b0485b72add308732174879ca8dd308011d758d10c17aa353ca574c27742f860c7d3c34836d285d30c7304b987a6c11b658e8a674c26ac17560c7304b985d6c1b3658e99d7d8398ad1d308010fe18365414c616b5040685a843eea0ac10bc053da614620cbb055d87aec1bb617db051d831ec3dce0b7b04e382e9c2fea0add0f6e83974105a2bdb0524555a645526b28b2b4c277412a61f5317ef831cc12364e91055e87e4c70222f80bf34c27742eb608db0639825cc3d360a5b058d8d6c412c55a6984ee8254ce8d20abd068d82c6c2ce60973042d8236c19265868ba34c27742f86087d11118264af0d3294904a9561a666a20992b434c20041cc61e9b0639821cc12d61781045082832df530a290b4453ea613ba0db51703826d2cf531ffd073151ea61c8a3410bdd4c37741aa60ce30b71838b2e753083b05fd8b01ac75334410bac50ea6702a3ef8bed4c32ec3d760ddb051d831ec174e2e1eb2d4c38a4149145a98b9a8268c191959a9856495fc2d3530d53162b8e684a65151a986a9832ec3d760ddb051d831ec3dce17872c0082922cd530c0106188919c56795aa99a6d82b72d5530d530f5d8be8414761733137050aa613b60c7b1300572a618020ddd065d85aec1bb6083b04ed87e9c17f60b590bac87ba42dd260a98bde87a6411817f2984ec82f6416d217913b94c5d647d5a0a30b394c23b412da088ebd94c5c543e2a16b4b594d1d241cc54b2986d98e79c12c55329905b83454410e17870b68828ecf4114d298f538ca04cd915529865d8ce04919145298f7382f9c1bb6093b065d87a9c12f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1780baeac200413ba1fa93cc051756100209dd3b6a85c543e2a171f06da826ac18e6175b1d7d82ee41c463aeabb6ad8b541c9e46d4b36ade6042fed46d585dc8a01af5ab09db0fed8376c10761ea70b3d96092c5ab0d0904a982e64a4aa1f45046282adc17725b5506d99ed541c1e0e45240a8277413560bab0bd5831cc12e60d73048d8366c1ab60abd14d48398af6ab0d95186156d5613ba0db32caa8de441c8a087305b9831cc2ee61e9b052d87c6c12c60e630bc987f0c5bcd5955b8aa87e143ddd495598fd8b002e2ab09dd252a831cc1056091b3382835cc17360963073187f0c157a17fd0401832143ddd4a558b4582cacc6e15255b62a820dce28a0bb925a282772d8ab509504009c65411ca3afb380a85d6c3eb608db066d8de4418e6167304b9835cc13560a6b0f4d835ac16360c6b21ca859d41c4609950fba85ad4158216a13c4a50e56100209dd347482af42daa08a30b5a8298c172a0d753c4a82284b449499587128dabae32b099505dc8388ce02a601504b185ad43d36099b0639859cc11d6091b0bad827ac113663e8b94acf30c1119529586009e3141bb9429586ee85e8c15d2083905919225411fa0dfb10e0917e2f12b08010ff08e31c2f0148958bd1984141645509585dc9c452c12b2c2b065d5025613b60bdb0fed8376c2fb6083b065d85f1c2cf616c70418879d41aa240c933a254c561b4e5824b18ac2654842a0db4be8ac354c158a16c5068a534561c120909040083424196216b111d45645610020d0904788e322e22b080104ee9c054a42a3afb0bad8236c18e6097304d582c6c1b6a09b506ca82e54157a0bd50bc054856c02a4814b10ac7f6ce1014215840083424135617ab0639835cc10e60d0b0705838241212288719d452056132a0db4b80adc7a418463148b00ac254c13560bab2ff2c31cc12e6175b06cd9376412c567e58400834243ffe0a810b4087a043e220891054882a24182e0b1706cb87e5c2eae08d70b6b82f5c1c02170105dc9479293cb175132925c79610220908a8f2c2e641752672506d982774bf4a786505369bd9418ae0aed070b8355c1c8a39e73fbc85e4c1cc60a5b06ad82d6c18e60d730bb982e2c1056091b0bad82bcc12162ec1040885a5c19e2332705048fb9cf1c16f65bd3290894fdf20e4d35b287a6c18e67225179a5ad9612c60e6305e187c8cdaca089704118aa1c51816d6586ee82f4418620cbb055d9bbe41bb617db04038341c3f4e1fe70711823641cae1eb90b5c85b942d3269a90bde8384c7bc97a6584ee83614182a4ce1070b905c497f21f9304ad825cc1b365b4507268258cec120a7d3f925e196c74a08b53fd2830541c2e08ed2da283934c9497fa5add28385abf4b1fb9044b9c8945e6a0c733b0287a6c10460962add2c29e4844a53a504769c1e2a74b0a793d6258e96d34a0c56a1d2c30541c2a2c010f738379c1bb6083b05a38c83c189a59a5a35283772d34b0ddd37929aa94182a0e15160087b9c1bce0ddb041d82d1c641e29c32352d8d141a8609fd063a5aa9614f229c3229490be410765f2532528385c641e63450722837a4944964a586c29338497f21f9304ad825cc1b36760904b18208cfe4b7c092ab457c963eda0e16b792c7ecc1a8a0a7914e19f092ce4b0ce12e929c20413b61fdb06ed820ec3d4e167b06f38b004b0495d2585368385c1b66452520a298492ca4b0bd10418514961c8a55693aec8bf7c18e6175b2092984962e220c56a092c2774cc4a4ce90731826d41b360c031f1d5989613ba4e990ffe8ebaab44b08a30b6a82832944b5629054b5c896184a7f8505118d55a844b5b4516005f096b70a35273e228a602984b1edd3a12df9142db95425856382f1c3cea0a8cbc12c2f441571582587269a0962dba0a5d072e94096d18a0a48b012d1a84e101402586a99c204182209db05ed87f6c5e8e0ddb0bed820ec2dda0cbb0f6387a9c128e17c70b3d8379ca38a0a491590839741ba20add37628327415ea09d3044687a8c3e6951c5854e82d4415ba0bf50686820c2dd8b0add054e8292456420dd1057a82a32f58b7805041d8d602d58b0d09048d82c6c18e60973059585c2c59a22212b662c2a84638d4cc58ba68337ae98b1f65166889fec1cc544c584d8827e2f18b0a990b4c90a12d18b2ed706a95231616f21678b862c59ec2e0e0a490b52827443d715f45871d8d8ec2f794f458fb887c62ee8b1f0705438fc02ce8b50810b5282922f68b3867052456d161c9a76f0b5a2d3a443f254b45b87c82f741c8a75d8b1a2c30041bba1fdb05fd87d1c10ce17bd19338290c10ea0d3505418230416420d58b8a2c5d94e4895145840482d941411414587229b912fc8b504506a9579161a6a08c0b722cb6f495d23442bb22c7ffc2f3a08acb322c288c73ce0c62bd22c38d4126a17bd0baa82302e48b0ce51d7d85d6c753a5e28be22c20ec10ce0ae731c2531161aa61fa704338376c10761ea70b3d8379c7e4216dd2822c2a74193a20a105245fe1614460bd8afc2c5ef42eaa5d78a7c2c254c2ea60ad7047b8936c4ff62cd0adc2c30045d8e4b858508834441181538597c88b61ac70b0ddd32c2973e41ca60875063a8220c2dfa17bcb2c2c8e1c1bb9458584ee85e4c3f26171313e85261610020ae104f085e02c30b09b13ae45061673c26d78bf42c304c13620cf1044982e4c63d60c08b342c39b43eda088ebd42c355c152e16972542c304ce50b089305c954a166fc26e29060750a1683f217bcbe42c377413d20de9260285ef2e90b080104ee8254c2e2a1f150b8f820fc11be16b504d582eac2f560c7304b9835cc2eb60d9b06ad8d35ace0b1e8b045598dc2f60b0e6d1cf356c163cfe24db070f9b8141b3608931f1d50c1649b60cef37028304c42494d058400827743e2a08950f6f837bc1cda089315b38d3ac15595105b37c8354ac20b0ddd06be82bf42eb15e0586a6828c2dc0b0e6d0f3f53816106a17acbb02c254c3ea62a031ce75181611b216b8bd02c38d42f795a0584ee8254c16c6176306c9548161a12) (ReplayFast.packedGroup 6 0x5ced85e893db2d9db0b510be8533b6e1026d2cba76c254c3f2617933bb087d4af1db09db0fed8376c10760cbb06bd87b1c3d4e167b06f39dc32dedb0b8d22ea53db696da7075315a9b6b41076088d043d839746ff54b6d8f6e8c4dca569536d86a98276c3fb60ddb041d832ec2cf60c0706f3820c493ca0b51046c82924e18a0e5d06d196aa2c2db1edd135e87a9c174e0ddb051d831ec3d76666d8618828c415a22ab0ad36c5a9415716a6d85a89f1b294db0c010f539b6b41bb608611f605f1b618020e5d052e991b414920c6117a2591b61bba0d530ba882d4414920c7b053d859ec3cf6097b06ed85f6c10760a3b049d87b1c160e0867050382f9c11b209d30b5c82434134617bd0faa8248c13e96dad8f5382e9c1bb60a3b063d87aec10620b5134d6c29242d4a3ef8b8d6d6cb42fd951ad86f3986b610766214a0d6c376c3e4e17ecaf56c2d443dea34c2a756c2d44153a227b04188343415b97aad84608ca0419756aad843398ea46882529505ac58ab61aa60bd10418832ec2d761ebb06ed820ec14760c7b072382f1c3dce0817045382e9c67ae17ed0fce82b74de5b0a9d064e8292413a616a518488d4447df15b2d86a982f443f3a0add054e83274149209d30b529f322da5b0a3106189d4b63da263f0aa96d24b4171a6315316a833943eca4f84a496c7efcd19a512d84008342419ca3afb0bad8236c15b60c7304b985dcc10161e730f858f7c2d45b0c010bd183514688263a905ac94a543d321f61394a8323414ba0ba2b216c7c0c3e69442d8f499cc34159a6fcd0bab835dc1b9e0ddf0fbf833fcd79a0c8eb7e6d2f343e8616d7067b830bc187e17ff0f479af361c8a674ca5e6d1ea4879a51cd04979ca32879b080104ee8254c2e2a1f15041f824fc3d6a45cd84d585eac18e60d730bad8356c60e151cd840090b341bae1ef72d028263c14b60b5b1c01831cc2ee61eb10558821cc1a16090b1120985342f0142cd84ee8254cf09a50cd34668330c15ae08f70fdf82e34e98a6314b466d7c3414ee0e5733a654336d69a70810fed820ec1bce474d05eb827dc17fe674d85dc9ed328e9b2c012d265ed3610027d4d06845ad3610020d09058b838dc145e0bb93ea6d05343f266d4d852d82d6c70060c730bb987ac41562087306858242c2f02168930a6cb34453f5414d84008342417c61fe323a48b02462b2387d1c688d7c463315a4d86a98276c17b61fdb3e9a8376c2fb6083b0f9387a9c11f617c70b3d8379cc71a17ecbc26c354c1b1e1ff70b479c204be1a09db05ed87f6c3e1e0ddb0bed820ece0ea1f270f53823ec2f8e167b06f385fb45802638da54083574153a0c9d05248274c134a2b2106e882bd42e5209ad04465a636b22a0e08a4c6d5a3414b60b5b1c01831cc2ee6087306858242cb22a3498ab46c7e4c2f26171329e08b02459a2284b10645ca362f520dcf0617834bc2fee75d527869c202991b09533a8687e4c2fc61f53179a8236c15b60c7304b985dcc10161e730f8593452be1b0b8d33f298b529e1b49550fed5dc3615ba0e5d052482d4410622bdb0686820b444f5730d8536823b4ce521e8f06c78323c3fee6024a686c5c442d3d750d852d82d6c461e0c730bb9822a410e6090b2f645c4362e220ccea886c254cd1c27da104a98296c1cb6095b0639859cc12e60d0b0f6d87cac59a24a0d8fa9834242fc61fc50611838cc1a3a59f8b606c32ec6702540cba06c7c74f7a9540db01a93ba4113a3e40bc06c304c3f260a5b072d831cc2ce6175b0f6d87ffc14f245f5053b859dc2d9e09570bdf85b7c18fe0e5705df8267c10fe0ba926fa833843e1e09b11c01537d6ede276091600954245e6945f584a982f141c4665f90fa9527d612f63137049d82f9c580141f5bcba9cbd41c9a1fff042685efaedeb2cd129c255bd61aa6167b06d38a9043fda081d0fae52bd617a22366b97ac254c14b65fe504ad50bd6ceea66c91fb79b1d4d5514cf58b8687d44124217b4b27ac2f8c184a7548bc7ac30041bba0c753d22821d2e1eb16f50f6e543d62e3a1edd0f538269c1bb617db041387e9c1c4e6534b3bacfdbccf6259a910f056dd659a21f6d39ea52dd616a20951130054dd618021fdb05fd87d1c16b20875063a87d84a7f155758618995d61ac208c0a2bac7db4f2eb1f9305f187f8caad1497586a9999d43fda081d273a996d411ba0c15343a539d6122a0815343a87d72cceb5a75040a98ed454815a7586ee9c1d4c0ea083b05218350c7dd54275bd82839b498ea0962b63ac2a743db94c75bfbc8ff9c2f2554758fce93812c8eb083b223ac369c1bce2c0119eb5a1d6dfaa0da6a43ac7d1ce969707586f394ed2a0eb5f450460581d6ce6a7d35160087b9c1bce0ddb041d82d1c10ce7634a3dac5ed4168e1f4706ed820ec3dce53b596009a0d2c76b0c7b2f9a859eafb6b170b335a8e082db6b0d5305a782f3c2e5e49f8b2dac354c3fda081d05e7823fc15fe0bbf066e825343d4e0da706ed820ec13b61fa70fa3978d2cd6b2891309451ad613b61fdb06ed820ec3d4e167b172054ad64c8216dcb15ac2f1c2f8e0ddb0bed87a9c13ce33d6ba5ac219cbc6954b5868382c1c1bb617db0f53829ec13ce4c24b85ac3054a16b0e15160087b9c1bce5f3586ed820ec168e77d4bb9ac217418ba5024b39ac2534988a68353e9a820ec3e8e7634b99ac5c7414aa0a2cb19ac7b74544217f4be9ac7f6c7646083b0b3d8379cfc8a3f20b29ade4d4ec694535863989422f26b0ddd0b8e829542f6a3267041a85ef4199a0b7d0516578d61bba57d53afc9d8d618020ddd063a821d41caa0955351ad79142f794a358fed8ec8c10760e5d0b3d9ef54a3f20a48b61ac33c49a094c358fed8ec8c10760a5d072e96f52f06b083b0fed95f52d06b167b06d38379ce84a3f20b01ac3934fd314035872285e0ce9095fd5a5c283002dfab083b27eac7d1cefab59a5190755f5618020e11058882302f7ab3efb06a956f562cf65024b5eada31474c14bd58b3d94c52e7ab49850fcc8216410020e09048482e841782))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81705bd8311c138e1fe70573882e4c24609ed25115848ee97a71aca091c30041ba21ed13a968292411820a9d3df682f241a4239b1056e5a88e19e21696a511c354c17a2642306ae83274153a09d30524826946122351111625908e18020ddd06a982b7414ba0e5d04e982924164a0b5105e4958742f7a09a323e185fd41a420cd4a3e1c37741aa609330691823649c3a1eb90b818320c3dca0852aee1c2774938608bd0f7b826fccb8708010684836ccb40a325936a65270e3d266fdd046f821dc2d3e0cbf0f5f836fc199e0c77066f836cc14f2497d0f9f98e0c19c25eed05e89990c18220c0106a99d50c3d126f4306ed8276c158e0bc70f738a8ec11821e7520648274c10620c2105928c152de870c0106a9832ec3d4e0831056e820843f3a0a5d0460822fc3fb6083b06f38274c1ba63a49067885fbaea870c0138a18376c3e760cbb041882084f7061f50b8a1c31ec1c8e0ac705e3829243cea0e5d0b5282234c9ba5482b321c30041aa60d5d34218376c18f60e47056382f1c3dce54250f3a903241346088d04e9829843e6a169d04d69a6b2d0870c010f9d832ec1062082104e487d44f7060861384087f6c812a083b0f728bf6af7070c01046090254128a17ef288685dbac7070c013b0492824b68a5d0306ae94c0cf10608c13d418376c19760a3106188c85c1c420dd105e8829243d5e0a7b34a485f6c2ede1efb04a29320af50716fb2941950943e4639e71f4f54a0e17a21eaf34a485dbc128a09e92641c29645c220d98aa41c3774a84a642d04465e20e18020d530f68830c4197616bb06ed820ec158e0bc72a128229c3cea088d059a85d842fda1f1d044e8274c19663ef8a981c276c55b60ddb04e48eac2ba070d53056e87e7414ba0e5d04e98374cd80661030f579a5242ede094530fe5840e18020ddd05e8830c419760abb06ed85f6c13b60c7b056382f1c3f4e1fe70460829243cea45a90bde87ef4d9916c03860087e0419824ffd05e8830c419760abb0b5d8376c2fb6083b063d8a8ec16f608a737a4829229ffb08012f7687abc58ce69490bc085dbc11420aa104a2827a41aa67609250496d1415ba17591708829741cba7bf104e987ef41ba60925104385c94b3e161fdb17e9ebf414620c313b0487b441ba20add151d87e7483597afd8b5d87aec10760a3b045382e9cddd162fd86a985e8c19da08bf3b0492824b68a0add04ce829741cba09d306e98244c124a737d0618832ec15760ddb0bed8201c3f4e0e0706b387f9c19b249950f99984142e45737d8600823443da208c110438276c55b63da715fd85c941bb60e4930828259c2fce3c7aa4bed657418020ddd06a99d6f419c26bbd0bf687e74da5a7609250496d1419760add06ed83274153a0c7b0b7d82f1c3f4e0817203e8274c149271ad0fc083744134a30910bde8366417d2579d04a28296280fb0c0106a98276c18f61f7b0f73936f411820a4904e985bc447816bbd8f938229c1bb6083b0b5d90ef618620a312edec254416a24dbda15483002eb7b5eed060082f44c55a095105a885d44ad7a66bd29b685fb411821f9d059a82b7415ea7081394a55af694da7608b35ec30043e4e08a706ed820ec13b60c7b04038341cee9208c105248236418c25a6cba5ec5c74a97b78ed289e82f44a17a083104a89a9b494da0adca85ec30041bba0d53065d82aec3d760ddb0bed828ec18f61fa70f7382dec138e1fe705d382b741cba0a5d05248274c164a0b5115ed958743f620c2d0bde8230463c209a304cc93872a27b0c0106ee8354cda5a76092da2832ec15760add06ed85f6c1cba0a5d063d8201c1a0e1fa705bd8271c3fce09d3052482c9416a22bdb27b4958743f62082d069185ef411822ebd046c8268c3da209990b5c5bf76b7ba47dd25ee87d3c113e53dca3eec38dc2d6e53dcadeec33dc187e4bdd86d99cf766b767b4ca9eec354cf2ba0ce10b7083784a1ba44dd058a85edc1bbe0d3f06d9829e4806a0b8d056f9d824b68a6d2d065d85aec1bb6083b063d82f1c102e08a72cae9c6b42fda2ebd0fce82b74193a0a9d067a8274c14920dd104d29ca54c9bb09ad1f7c51376100217810f39825cc11b63afb16335437610020d81071882edc1aee09f738a2829e4be1a0a7736ae879dcec125b453696832ec1bb60c7b05e38205cb65a20b8b6aec34b4da5a16bb041d8229cd2ba17ecbcaed5a74a0b9595d86769a5762e3a0c0106ee8354cf1da70813b0496d14da5a0add065d82aec1cba0a5d06ed85f6c13a6173b0bdd831ec3f4e0b7b04e387f9c14920b2505a88af6cac3a1fb10bde823042e6a1e990f6897522a0bb080104ee8254cf9da17150f8a87ad41b6645ccabcec30041bba0d533b0496d14da5a1f9d065d82aec15ba0ddb0bed83274153a09db063d82f1c3f4e08171f7c834ec1b7609d30524829c42de20e29184898fc4118217bd05f48b76aad3b08010684827741b02093106989c514a28a080b0485965c418e61773048d82d6c4621749d860899074d439649d85c698b52893b0c0125049d824b68a6d2d065d82aec2d761ebb36f68376c2fb6083b051d8276c2f760c7b0b4382f1c3f4e1767047382dec15ce17873c0e823043da2451d351682d4415ea34c2a28ec30041bba6e1d1a2098ea43d320b610fb085ef4cfda7ff9230e5b8761a8a5ef8a70ec201c1a0e4604ab0ec9c44124617f4a30ec5a4c3dfa0852ad0ec7c8c7d3d6a1d86ee9c204122209db0fed838ec1bb6083b049d832ec108e1ec735f6590763d4e688138045e07618021f8104a8837c4cfda16e527f682924a3520e5d064e82b729fdb1e89054e887ec1b4967ed868a8fbe4f7db0a9d0b648af6ad7db167b06338d104804a5ead159093ab419fa0cd4b6f6c2f44f3da77492504820ec3fb66aacbcf6dc20412224a6d29b6527b61c2a2c01304a820c2c3db1f61043a507b61a8a6804bf76c2d4453415eed97d587abadddb1eb11c0199bb2eddb0cc9048e87d4acddb1f930ff182f8c8e92387cb576c246c16360c7304b98202c2e16307cbe76d44b4f699) (ReplayFast.packedGroup 6 0x690bbdf982ee4dc15710b87269802aa2171e731610931ca82171eaf0f9f821e4a1e56e0badf982a7c2d7e0db3053c839342e1e540b22948254c1aa679792774822fc14ba5c1304e98296c1ba63c88aa05c3384e1025eed0fed820ecd7aa3a610f5289b5aa0177ad52fea5802e17a26bc9301a954a418616ff3854e85bd412a221e12aba85ed28fe731a9136d5efced7e65bf38ba69abcad7e70e450b8752fce13ba095305b185d8c3ec60b53059f826fc2e9a52f306c287f94ade60ce104c7836cc13260a5b063982fac1a3e79792774835fc133a0cf1065655bce1b66099304c79d434128a0aeeb579c29e42e226fd512c054bcef5aa5fd525ea820ec14f24fd4b679c254c116a40f305a98375c3dee58f2bc79c2d34e0e958f3b8798263c2f0a0d1eb879d970c131d50f385a69f4d485e940f384ee9edcc15ae08f7051e82ee48ee61f85070f51dcec346168ebdb9c7ffcbce608d70bbb87e7c17720db332b950dce8e9238d0beb9dcbd4f2e95d738f6882382dae70c0106ee837a413d25074b2b9de5cc1c8a73dcbcb9c7ffc151d59738fc28287ad2e71fdb24b9c2fec10ce4172a8b9c26a42d520a48a0b9c2d64a52a1758af39c2ea41c9a747338499927414ee1e9f25395e9ce93120d52ad39c5aec2cf652f0a539c36cca4e572738670910b2a4e70bb93e39839143e1d7c73963387c3c6f22552ca639d14cc12a5747384ba91ea4df656473aea98377288e70e450f475e1ce1c8a1ff6ac39c7a9c174e0ddb051d831ec3d766ced05245fece18020e6111705bece1a1251b30f8882a24182e0b1706cb87e5c2eae16d705eb82ee4f3660e172ad99e18c3d660e152216926caab677d353b299c204936579b38670926cc8f266792a4d9c3854d6a62c00a8d9d1accca660e310f5b836cced66674d061b5dace186e379105dc8b19a8d670c010f488264417221f8904248285c172e09d70feb927b414f258b2a659c32ec3d760ddb051d87b9c174e33d6ac59c20c419761ebb06ed828ec178e1ee705d382ee4b6660c972399836cc5f560916a399c36cc58ce7332ad99c36cc58ce53333999cde44122d533386a9836cc819209d3064e82b743f3a0b5724c68245aca670bb93499514ce10e60c73052d9f682d2670d53291987fb4103a0d7705e785e7c17be7a33056e87a9c1bb609db38409604af4671eb316339c8cc6f220c8eb919ded34191d523386008342412a65ed305a285d143e8a08c5066282adc1a9e1f1f052f82d7c111249d306708383c8ba61eb304f28385458021ee704f38379c17ce7e6306ed85f6c1076093b05e8832ec11f61fdb04bd820c412a20b5104608c584149145d3a67191ad4e10159d3870a9cb4c580149d3853c90a4cd6a62c0119eb9338c1c1d5ed3a32987acc13ca0c15070a82ecc2f6670d306709334c2d6e5252b969c7b9c17ce2a6b06ed824ec1976097b33365334ed6a668d316338de441aa60d8f0f478274ad1a70cf704fb8b002e1a70d533ea9838dc2d6e0bb7067b827dc13a61ee706f38376c10760cbb0fed933b2d6a71ee705f38376c12760cbb04bd8bcf2faa7549326a95754e1bd2330f0bac5354eaaa67b4d05875554ef2a60e2f22169b6d2f2a7442d06ee8354cbca61ec306e187a3c5f567e53a57a87ebabca75b4516009ed341b1d7653be9a829e4e1026492a329de64c19c24793212985adc1b66525396338de44121d4253860083774f7260ddd2a29836f4cf255453860083774cf260e6904b485cbc3d7a09bd383a820ec17f60e670bd1829e4580e095906a285d0acf270a79324951e4e99c65112bdc9c2a542d2a0e3f0b9f9b64ae7270a7906a283454b10241ecbec9c28c442d6616cb6c9dfbb493ea62b50524837441cba088cbcc9c30041bba0db33a4991a4cd5260a950b4a82edc1c7e173f04a082c3c7e7608792e7651a4e99c61e8f053c9824ad5275293071b9ed343fed5293853c910b4c92542938f5382e9c1bb60a3b0f5d90ef2e92716b72a49ded34121d6493b01a9b4b49dd20a9d065d839746cc17093b3f282e341cad60938ffb8363c18020d53058796574e2266bbd36969d824b68a4a09065d82aec1bb617db04ed831ec2df60bc7040b82dec138e4123248985bb43f3a4a8138d699b8a922773a30bf65c44ebe466fcca889c33841c2e4a1304f685bb43d1e0b0f06c78323c3fee0c3704879738c14f273a2a509c7a3c3fee0d8f05878243c186e5412ae09c254c3f26458505f18880aa8277813324e82efc8fc57813a3f19604e18020d530ff68207415ba0a790f5382e9c1bb60a3b04ed87aec18623c77051851f8e14f27609250496d14b9c66bbd3696832ec15760ddb0bed8276c18f616fb072382f1c102e0b7b04e39048c83c6080f38d693c8ca17941e386008354c1872595d0bf687e7415ba66e3864e82a7413a6407d052487e04134a579d18488251476023466ae71d92743e1d6ce38f898d79a99c70d0904a99e18c168a17450fa282314198a0997055b87adc1c9e0d4f0b8f87c7c2f3e0c5f052f8357c16be0889054f9318c1b6671631bc8821cc16e60a792f86831cc2ee61e9f0f4d8296c3e366e630fc9822bc3fc6333d16ee5c58ededa1e9f3f31821e4dcc57e6384578836cd8c56e6385e89bc8c18626bbd26948b15cee920cbb041d8376c1a8e0c7b05e38205c9e4654bd38d65b18e6ffa2ddca631c27b42dda0a792f869ce8c3d3d7863840082774cb4617a90fd4831a4126e094f0ba78373c105e0c2f0497834bc119e0a792ad1827b42dda63a339d1c3514e93a449cb1d1c2b3c171a0e2314d7826cc12ca3f85179a5568e1b6675d4b2d1c277495460b3d0b9e82b5c11ee0a3d0b5f9868e1b664f85126d87a6c1b360c7304b9821cc3f360a0b04ad8de446bd61792a551c2004bb860a810f408305c162e0d970fcb85d5c2dae0dd705eb99f9418ae0b8d072b829e41b66572306709bc8c5f560896af91c3514e9396f2385e89e7b29e470d5306ae9bcb2ae4776092da29aef4da5a0cbb055d85aec1bb617db041d831ec100e0d07072382f1c3f4e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c105249f6a412423ae0b59dc29e4e6754b3b8b7a87d42e6774a3b04ed87f6c1bb6083b065d8221c108e0b4705138a60414621eb30bf283054163e47a9156d8272414a20b510564831fc1c5a1ff905dc82b542dde1f6d063a85a0ca2194a3b860099e6c3d6609e50bf2830541c8a76db31ed9e0ec118243a91fed510ee3ff217e8bc1dc8b14c075583b860085a0c18ea092105909dca2c07743a90600830c414620921051085ed4f7b6092d21908289af7b73ef93b0485c341bb608dd065387a72c7b70c0105a385d1c3e8e0ddb0bed820ec18f60e27055385aec1b4e0a490618828c49b7a0d29049082544144208dd049687a72edb746db0fa3820ecb4e546db86009156c11827d5b190b832ec15760ddb0bed85cec1a4e0dbb05bd8321c188e0e27058f91d6ce66a7d6b063f87cc410e216ef051a821b416fe0d6d067893f2ca21a1f65060451d6ebe360b51054e82f241ce217f9051a821d418b25d72beadc30042d06087506b087d8418623ead05ac5156e18020cc10528828c419760abb0b5d87aec1bb617db041d828ec1a4e0b7b064382fec174e0b1f3e2d87db484b61683063a82c842eb1425ba7e59516af8b70a9d04aa8cdec11ba0e0d0bda5516e10020c7f3bcd82f243ff2175d0b7787eb4a21609b1288682dfc2f021f65047883022ef3717b13e8585bbacf37080106848a6044576083b05fd82a1c148e1f47049385c9cafd60db307229406c3eda6f1b0724966a4fad6549b06608294414621ebb051d82e9c2dba1edd04ce837241a2a1ff90b9285bbca2160c130bc087e4c14b6750d06398328411420d0b05458b344df51549b860082304e1360c3105188358416a255f8b84dc7aec14760ba70f6e82a74be370ad51c115bc6e18020d09350d9b86c1182591b065d87aec1bb60a3b063d82e9c149216dd0be48317416fe2337058f8b3442d124fcb06788f5eab2370c010618828c49b7a0d6106ed85ed43d4e70f5056a5b86efb520c0105188254414420e2104029e0342ddd6a1b86009ccd4d81a0c3105189706c16aa5eeaae0dc300411824dbd04b082b442da20ddb052c8292470ce1f3b0fec87d42a0370c010b41831d410ea0b590bac87d84164208c0abf5c36143dca46eb063d8376c19760ca70f53830c414621edd2f35827242d060db304a282c7c2dde59eb05dc9bbaab3d70c013375835b416fe086d049a82ed411825eeb8510824b2ddd7790b2886831bc7ede0c7eb375d924c3d3946ebbab58376c7df20e49247583424128a0b1f0b77836cc3eda4fcb04d88304c3f260a5b06398342c59a262610b44523ae2d060c750f4a825141b6661290fb682c7c2dde091b0b8d826c418260c7306b987bac14b616eb05e682e4c11261f4cbeb5c2274f7515d6b9e7585ed412aa1e9cbab5c32ec3d4e3e80b2b5c276c3fb60ddb041d832ec2cf60c313915828c2c2d70ddb041d8276cb4e55e6b8600831d410ea092132ba559ae10760a7914c0519ae1bba09db071d91be41bb6093b05a38319ccb0a0c75043a83954110617bcba35c2f446b860c30b235c308ced55446b86a987ffc3fda081d0bbf832fc2e9a08dcb035c2db43eda170ebfd5c27743f16084b0639825cc12360d9b126d82af2f75743a537e583134d5e61fe529d5d0be410761fdb2a955f6ae189a5dabacd5820ec2cf60da706f38b0042dba77353342566ae3fb61f4704339dc2cf1ea6684b0d5dc1d4fa6a083b0fa39674ca1ea56aabb55c28747c2156ab860083774e0ea60753e9a9311410760b3b05dd87d1c184e172725458233417ca1fe5334299cac2f7a3267068182c0c12aa086d046085bc41cc258730f6e83274153a16f517d085f42ce570c0106ee82df41afa177d0fbe85ed4126a08c104a898cd42e420a9d3ba2829c2ea570e152112554ae3e8e452924c5514ae1bba1f9d0b6e87a9c1b4e0ddb041d8209c1a4e1fa70fa38233490554e2ba265830541c2a2c0105d985ecc1bce083b0fed948aae4570ac932d4548ae18020ddd261583254152a6cf335c5530aec8566cf32a15dc434db69642bb84096d1288570c4d31655e0aee75263caac15c25348f69682b871183762905754753c7a8340c8ef1602bba7c87d4a80570d4f054f978d43d3d6fcb84a6969d29f97090b0bb982d6c2f265ecb0fc95ef2e189a0cceade5c3914dd960c08a5e5d8f2ce797083b0fed9972ac7970b8706d38fc842dba0d5335ea8e98415662cd6b2e5d5f549fa945cb86d99f5caf3970c010fed82fec3e8e08672cd282304ee1661ed06ac57b2e3e2644d0b765c202c12165971063985dcc16b66b44bd65c7da41bf15acb8b3d8369cd0494acb84a9820943f2276ecb165c30041bba0c95054a85ed419bd4ccb8fdc85abae9970c752c45821d2c9973bc7072c5132e18020ddd36799292c12d20d69071b8353c145e0b2f066785d34f0e60b9933a555d2e58225c12b3a5c2004e21a0a7906d990be410760bfb160387b94128a1ff705278213c82e2790b0bc79e92c3eca1fa526469222c15420ca136859792c3f2672410bc95792e14b60b5b063985dcc1056090b2e85965e2f497510d0b67952d4f0494a4b86849de2c19120bb7047b87bdc10ee174d041b9c51488960d8535795112e14f21711357990be410761fdb05fd87d1c10ce41713b8582da499160874bbc5c30041bba4bf331c583254152a6b8ba6628337c14f2171111dd58e2ed2160d850ff299c2c2e9a758aa6c5c26c4c7f1758ba8059562e85f24529041d87f6c3e8e4a8b24c5c30041aa6603527748397414ba09d30b4e8292418f60ddb0f9d832ec14620c313354933d295170c013ec99bfccc2d9628b863a821d499160b2104fe9a8d299170c012845825643ec208c0a245cad9c11264184ac45c3004ae160ddca445c20043d822cc6a845c3774ee160c75043a825642eaa4f0b854185ef2ee1775f906ee55c2e186a5f84b385c2a7c2d7e0db32c85825142e1e17ef0bb79e42c82167d0b85dc94432ba171f7906045b42e12360d1b0639859cc9f420c2b2cbc5e42e1b726948ac85d86b497a9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a97334bd3f541076167b28b956a5e9faa083b0b5d9c05cbfce0e3b06ed824ec13f60b4706339d25e1bba770b063a821d416b20e5527855a25e59a20d6d0685831cc14b61f930bc985c4ca7816f178fff8304c1cda0b9305e28224caae21ef904d882a3a962f0ddd0fff87f94102a0bb9340b8276c1c760ddb049d82d1c18ce6a170b41984a418ea0875048d83954128a0c730bde82a3c143e08ef052d8304c3eda0e3505c98224c2cfd6a178fff9485c128a08eea90bc7ffcf02e167f0fff82a3c143e0d6d0678826c4466e2cd12de55e05e1bba770b3cb35a05e90ea083b380bc5aec2cf60c01061892dd4bc095fe78618976f4bc094fe7adf39259c1b2e16b7044f82ee4d7cd5be784a79259ad7cf73e704879259ae7cf0d5307229259c18920b45056285b143d8a0e5f0baf8362419a65ce70f59830541c2a09150fd99c99c2d065375041d85aecf9f20c312f0282544814e0ddb057d827ec168e1759063a829541caa5b270bf45739e12a65b6706d99c99cc252091b058d831cc12e60dcb05958296c2e1608db166882ea414f261270fb68251413de096f0609980ac17255b6785a1835148cd66367050a9ce4ac6cf7e6705a38231c198e0ddb051d824ec3f4e16e70ffd95fe2f2cf0c75043a83954f4094967a8b38285492e95167a0b3996d4b4e94167870a925d2fccf0c013193831d410ea0ddb04aa827ec11821f6105ac5699e11ba09150fae5299ec34e1ea6b933da19c168a09970f5b87c7c1c1e5867048a95bd410761fdb0fa38219c805558678fb6938aad0cf6fa70fdb8327c2e226d073165824545b7656f4b7d3dee9c1b0a0e450fc28293c13de7486bdd3d769c1bae0df7059785d7c918e7b07271587db4131d5da786a99289c158a1ec506cb85adc136e0b4f072f8362419a60ba905dc9fa9ac34f0ddb04ed95f52fd4f4d0d053c9f49c182a4fd5041d85aec1b4e5e05061882544814e0ddb04fd8221c168e54a70b8e8295411ba170d0bda5529e121e1f6d37658b19c938e2cd132e39f89c12de64732d935029e180209db0fd398c9c1182770b06638258412761ffb05ac56c9e137608870fb3831c41a261ff8b193c276c3f4e5e34be93d849c128a090f04f7825bc3eda4fcb0609826c4a21649c70fc98b344fc4e3802b093df45461424fd4bf13c2004182609b10fc983024178a0e5b0650859cc2f020bcb30835289e17726c27058b834dc844f0ba9271587db43fed6c278b8899b1c1c620c17057b82ea4186e1f6d053c9271c59a24475041d87d1c10ce770b06ee831d410ea0e550bde838d4150609772ee382d6417f6083b0b5d8fc842dea0a30aee3c2514196e1f370678826c4b79565c7840083424ddda090919d483822938f0d0b0b85831cc12e61e9b052d82c6c2f261f930ff19dd8486e566c7a46382b5c820e0ba930d59e3ccfa6a6075041d87d1c184e0927043387ffc3fea752b3c9a85e348a56176b2ba58355a918f6487050a999d2a18f3bfb3b855831e1bba1f4704338c83cee161ee91375821d2ae8f0c4d235095f54bb557b478b8782bb4111d6b478f46907d2968f6c3506f75cd1e116a6346a9a3c7e141bdd63478fff9351c185e0c3f2f3987bfa9a8f080104ee8254c3ffe4047058a85c543e2a0cbd0bcb836dc3e9e0ddf0bef824f4e48e1e8d05c682b7c1a1e524707229211c14460ce11ca45c91eb50e4686a923c343c1c8a40350f4682e341b1a0adf2423833843d6a3d6b17d5826ac8a6a0c62a423dcb4c8526752b24e18cf5a808f080104ee8254c3ffe65870fa985d6c18e61e9b367985ea43f52174f06e785f3cfb0e2f3b05675f61e169a727339698b004189e1f85336a5961e14460c25040082774d9e61fa90634834f413b20d4b05a5831cc2ce61f9b072d8805c17c67558a343c2004f65209dcad43c254c13562d3b05d55ca1e12a60aa3332287d4a850f09533e43d93d43ea55c87b4b99b21e107616bb3a355d21e122e0c3735835921efb564e2aa243c20ecadea5acaac43c7e9c10ce0c6706ed820ec12760cbb0b3d838ec672d6f07848a82054142a6fd52b7a59c1e175246a12fea5ec1e122a78352b7a5ac1e17525bf2a583c33c44ccd7307843982dcc18e61773052d87c6c8b096d07860083774192a0a9505ef838fc2dbe582b066f5a41e189a4907a85a92f2ae20f0be3394282a92c20f0bb13d655041e15ae0dd733f25781e12a6086525065381e1bba0d5306b18338c15c616e30f7182f5c13ee0d2f05af834fc17fe16bd04699901c1b7e17832a03c2db4d9e5640786c79acec12e26fbb3efd82d1c3e8e0ddb041d85eec18f60d270b5d8369cf7f663db05248385454cd7bfb860087a2494f60e613fd985f441c2a09c90f6e5f7ee8ef676fb0f449a7ec14f22981041d821ec2e4e4a7aacfdc7db48b9569fb860087e0414f229812cd4820ec3fb60a4704939f5aca93576fba57d838a4125216dd05d3828ec3d763bdaa57dc300414920c7b053d859ec1bb617db041d87cec19760ca70f5387eec3fb616dd0f6e93dec3f02176107309fecc2f6a17d1063c92cea9ef70c010f78823041b5a5d6aa3bdc7acc1c2a0e453d3d8376c19760847051387a9c18620a313fd9838a4d2f60a49053d85f6c3f760b27253d5a5ee180209c9052882d44159208dd04609f5ac17b60ad50bed85ed43f760dad0f785e9ee2f760d27293d9c9ea94f754750f785c9eea8ea09f0a93dc20041a1217c9049497eec3e4216f105bf82c7c1ada2b6727e58296c18e60873068585e0459a21689045883022bf774e0506f85beee1802168330dd85f94182a0e1521dd87a241c5263db06189f56cb0767aaca1dddb6ec168e616b0fa35b6ee18027d5b2c1d8230413b6656b1ed38376c15f609fb0443910ec2eb161bb86009d2ec3d124cbb043a85d84d5760ddb065d87a9c3dba09c9365d5aaee2f762a3b0f78836b42dba0ba7051d87aecd9770a790518532eeacd61f46ba5dd92ec14f263dab25dc300418ea08750bb093cec1bb61ea70b6e824a41b5a0a490f788fcf414f54f3b86008276c18f6) (ReplayFast.packedGroup 6 0x58af072282ea4efae4c0f0bf7562be173268afa5979753a915f60af040a94d3c2e1d60af8b8797cbc182a5676af97d2d3cae9d6f2f8600837743ffe0c95054a8327c17be1fdf3597c2ea4d7154b2fa1a79c33caa5e744f268685d34ea1e09752567836ccca5d552f872f9d13aca5f6dcf2f179a4bc189a534eb497c3134a25e4c352bea544bea16a64870b419e5dcb5955e2f86008354c158a1ec504e2836249a1a0ba90ba6829e49faa083b0722822ec2d7609070618828c43da277cf0fa883884144209ef0f929a33c12de343b05fc85f6c110e0dfb0ba38376c3f4e508abbe7c3774cd5209db071d8376c127609fb05a38319cf1ae770b0bde82d6415060874b6e7c7ca41cca0b651668832a41a166ac5063987a6cfb6a61290f469a25c8aee4d0d05cf829e49faa08350fce820ec2d8e1fc70f3a968743e194acf86c282054128a4577072f825bc13de0db30f929a33c1cca0ca93562984a43eda510cb467c7db4d5ee790ab867c354c3fda081d05d485d34ec1e504f046e53d3e94ce558ebba7c2054a69d574fad65820ec946a1f47043395f54caed4b4f9600914dca169534f850a9cf2cf31d434f8baf833fce89d5d4f87229b53ee29e0c9f05ef9332c2e226bd71520831ec1bb60b4722155c53e949e175f067f821bc3f726a4f3727d5f543fb6083b0b3d8379c54822c010626928d2d49f524f22bb5293eb31e6b8f2a275493e102a2a412127c59ec10765c4f8fed8219cee164972ba27c2ea48aed544f86a99fe3c3fda081d2dc79013c88d6760f2827c7a9cfaf2770aa027c31349ce97f8fbdd582054142a2a410b3d820ec2e9a4fd4a3c7dabb415623186adc7c7ee41b5d6b8fabea8276c3fb60ddb041d87a9c1bce0c4d3cc79563c58025acaaac7c354c3fda081d2d335e63e122a56f4acc7c354c158a1ec504e28397c1b120cd3065787ee49a1a0ba90ba6836cc13de0bb93a87825d4f91e5d0f2886825bc128a60572ceb5f23ec2524c8f20e482c6a991f612906c18246c16360c7304b98262c1a960b2b0b6d85c2c129608db0fac9f43c12de094527ea820ec117616bb048382d9c146242950bc887d44d0560cc106745f43ebc0e6af6ae87d175cb3556d0f854293d141909750fb9f38267aaa1f0d530ff68207417be08ff057f832fcc252091b058d831cc12e60a5b046d9183cec1f17110ba6829e4a41d460f84a9829b415da0a7f04499c83e5ba20b92a907d699c3d4e0da706ed820ec13b66976a607c7db410020d0930948246c1636171b0f8d831cc12e60d730bb98202c11160b2b0f758296c2e1608db0b7582dcc59a249f70fb8833c416e217810fa685a2411626aed04e0957dc524a0ae4aafbc254c174a170527b087d4c2fa60b92a4fbc20041a120e09060485b042f020aa13d7b82294782176f786ee8354c3d860dc33f295ebded5ee3a46ad7bc5c44b90d6af784a9984a412360b1b0639825cc165608db1a4087d4a99ef6129068d85c6c2ce60d7306158272c2cf25b76a47bc20041a1269d72bbb832842fe20b710bc085a2413822924abbbc2004181259790f588991ab6ef0cf104498848296ef0bfb04338c83cc6ef0b5904f4837a4c1515d77a51a96b2c10761f470433995deee1674caa2bbc5c44f7557977a51a820ecf7ad697786009b9dc1bb971778600837742e222581041d87f6cdcef0bfb0fa38219cc5155677853c85c44ab1546778600837743ffe1f410734825a43e2e0d3705a782f3c3f9e0e2f0b97829043d7a7cb70b4190adcc3ae612906678246c16360c7304b98202c2e167ab7053687bb415da1ff704e79dbd419c2174d05d4829e412b209fb06fd82fec3ff60ddb0bed820ec12760c7b0f738311c2d760da706638b00418620a312b5b87ed415aa16f505a88ec8415b956b78b868374455020adcbd5bdef2c966e1fe5040a9c43485f23d2104ac50ade3f0a0a4ebe5bd089c14da787306d99875c58ce6ecb066782bb43fee09cf344b88cdcb8267c37052d831cc15960a4f279bc200419e25bcb0f58826c42f02167905509122a966f7d37070a85ecc176661d72a155f4de9a6e0ba9053c918da9a6f0ba9053c984daaa6f083b3a068fc828a6f783506f35e4de16e26c04ac9bcd70cc1ad693796689f0da926f1fff30eb82afaa26f0b713c80584de3fee763706679932c2d06176d27155d8de168664caab1bc5d2c12e617caa31bdd0dcd86e17112beb9642a946f08010f409d75aa46f080106c09875c10ed7c3786b69a63412116c378fa79875ce2197437a21b87d3cc3ae4dd6a21bd1f5cafae710b06a983934c06a5b4527748397414ba09d30b4e85cccf68977d7b035938aaafaf0b1530eb8337a8faf08b539eb5ef5e3e8e08673a655af5e180243d706ee5cf5e18020ddd348390f5e192a0a95266288eeadbaf097527f35375ef796782abaebd875c18ad55d79600946b4ea5545d7841d85aecb3af0bd128eb5a75e2f0a54d735765c75e108a4d14a8ebc3934186161d78fff87a4c1b6617832a0385ea42e2e093707278253c2e9e0dcf0be7830bc125e0d2f05d485fdc1c8a08ed053c9d754e51a752aaa6bc38243d622d46a26bd235c2e1d78d78f7498414107168d7853c9cd1a91af0b6d2f395c35ee50e178ca86bc39148ae960d7b7ab91d5c3ffe6e970bdf5bd5eaeae5e973dd59f15aaeaf65573dab91d5ede0e7baabdabc7ffc2cfe6e572f4b829e49faa083b0b5d859ecbaaf0c010618828c41ba21ed11e1d5955e13b60e3b06ed824ec13f60b47063397a5c3ffe7bab0b3f9e95cdcaf1fff04a282a3c143e08ef06b694432f4af0ddd3b85821d418ea0c350bde827f414f21758be2bc7ffc151e0835202b829e4a0ae09db071d8376c12760b4706339dc2c10e95057bfcb9815edfaa16baa02bc7f94b72d7f978600830c414620dd10f688a8ec11820ddb04908e3aab72f0c010fff82514143e08ef2886966ac107616bb0b3d830c414620dd10f688292454760a5106ed82304168e0e3b043a824ec18ce770aaf4bc20549d2d6e97a58b9da5a9d2f0a15334b5da5e14f2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x988186c78323c121e0b0f06878245c186e655f06d9829b415da7b475b80835e4188a0ba90ba699cfcc252091b06398296ca509b701860782515b20247a90ba6829e4ce7e773f0b41984a4101e0d1b0b8d8df84141e1f250b39835cc185609cb0b3c832143fd24a0905ac6f4063e4a0cf1258382fac2fd61feb0639859cc2ee6080b059585b2c1c560c09057292314b6edb901860991313b2030a1536d78a903d2030a6d23af6a4061c8aa100e480c7ffc157e0cdf0f5f832fc18ee0dbf291f684063d260db330eb9bb2c58cec4015700836fcea7dae0186eeba804177a171132af82bb416fe689724e39704ccb8e0a5b063982b2c9e6e0b1ef500ff004de5e0aed04ef9a25c938e5c1332e38296c18e60acb279b82fbbf80372af057682ea42e9a467f05cf9a25c938e5c1332e38296c18e60acb279b827bb880309530fff837fc10be1fdf249b8e24c14f2171129af94dfc73ce09dd0fff82b34938e2cd132e394ffcd7fe175b06398296c3f2617930ff182af43e260a1eb5ffc7ffcfefe55ff0b3f54ffe1a121fff04a28287c11de09b1389f944dc181155ffa2ff997fed90e5c4ea2ffc30041bba1fff05d78bb04f2161e8d04779b6bc8dfe083b0fed82fec10ce320f3b8598dda8dff0c0104ee85aec18625d5704ed838ec1bb6093b04fd82d1c18ce770b05ac85d6412c20b6936b9837f41c6a0abd0fda87f8c10461e9519e15fdfe3ffe0d2d3a7682fb4d68e0e5b04539aef42ce6083b0bdf82d2cdcae797ea9bfc7ffc102a51730b3d9b6bc107608ef04339a524ee16697305d75e5fe3ffe16bb0b3d9d1ac175e2ec10f469755c13b60e3b06ed824ec18ce770b1e7d599fe13ae4bdea33fc36cc1c8a6ecb16339271c59a265c70670829e4ea565cbf06bc82514ee7e5bbf2e098296c1cb6095b0639859cc12e60acb0bad87b6c2ed64f370f97909d48f7e1fef071190a1a8f7f1fff04ba9c35ab77f09dd04a9826bc9d7e081f0f929d6fc3f2617930ff182f8cd9c575bf84008296c1cb60c730b39823ac2eb630270645827ac3e9a1eb1256582704f2e22814a75fc388cec1276f1215f87e4c14b6095b0639825cc1236175b06cd962fa857f1fe305f191fcab97f4cbf2b1487dba997f5c13052d831cc15964f372b14829bab17f095306a98388c18c628c10fa98a6c41ba60c2504e98fb6c4065773fac439dc2cb5ed673f853c85c44ea5647a92e098296c1cb60c730b3985d6c3db676f13b0489cecc601753faf3987afc2d3e0cbf062b82ea49c560e4d361f5c4fe13620c130fc98296c1cb60b5b0639859cc2ee60acb05e58242c3df20df90604955c43ee2488aa91fdcabcd87e1e8d05a69237c3e7d6c3f8536990fc18be5e73054f590fe17726cf3043b8337c2d3e0ccf0b5f8315c89ae0ba906d983914dd960a7924e39270c58ce2cd132e38b00419c276f0a5efc30043ffe0d4105a087c44142e0b97066b87b5c2fae7cdf05369677c116a5e72acefc295c15da0b57048b836cc1c8a5c13119b9cc1cd12e0a5b05ad831cc2ee60acb04859a4dc17724f370f4b5cb7e1c9a61d7052b85c44e4bd7cdfb0eb91d7c14ad6cdfba6f9cd7c161d74dfa46f9cd7c106d64df8ba682ea4ce0e4e2b06b6879da91bf0db3397a9037ce6be0c36a06fdcd7c122e0c8f3baf829b496bd775fb6af87a3c1b1e7caea3afc5c44cabd7b5f86d99cbd4a1ae7972a5afd1ea4f2e9735f8722967eaa6bf1fff0f7f837fc2efe415f055f5b57e3ffe085f04af87d7cef5d655f86a987ffc82be0ad30feb82fdc1bfe174d05d49381a82bf1fff05269997c168a0b970f5b9b17c3f3d665f8fff9c97c2fae0df70baf9b17c13fd725f8fff9d17c3dae0af7072f85bfcd8bf70b5224397ebae8bf0db3053c82ee418021fff314f87a4413220d910fc48335c10820e41274f82054182a1ee523cf932cc3fa1479f8fe8832ec157616bb0f5d8376c2fb6083b051d85bec3f4e1ee7062382fec3e8e0ba70b6e9dc2c18ea087506ee9e9cc161a0c35056a92bd41b3209fd04ac53a7e8d3e4eef041d85aec3fa1469f8fe8832ec2d760ddb041d87e9ce8de50eeb14fc7ffc8f5e701f0bbb87ddc2f9e085f0bef82e64bf5e083b0b5d859ec3ffe609f2cb99ba5ac13f1fff0bdf82a3c3ffe0e4528b9830c4883e593730948246c1a360b1b0b8d87c6c18e6167304b9835cc2ee6080b06e582cac3dd60a5b0b6d85e2c1856170b046d8272c2dd60b730fb69487c3e9a0a1f3e87859e43ffe0bd12eab8ab6c175e0e490f92923dcd589521f840087ffcd26e6f170b3c8287c983f0cf10449933dcd98a6d78a20fcb3442e160973058d984a4b26d701f8600941bc1c620b89049b85edc188209893377859dcbdde0d85040a830543dca0de520f69be9cc252091b058d8251418e609730f9b832dc186e080b052d85c2c13620c130fb68b34418120b930b829abdabddf0ba9323a93bbe17f61f4704339d25acddf097505d4933bc182a2c010f738379c1bb6083b0f9d832ec146260c70fa8533bea9de0e45061b553beeade7d6f2637830dc3eda60ef041d8219ca1df770b2b37583be1aa608bb0b5d8301c120e16a71f909ef54146259d728828374c16661f51066c820e47cae0ae90f9b5f5be128a0c370f9b87db4f019756f8b41984a412360b1b0639825cc165616db0b858236cccde0945061b87cdc196e2cd12f03990c2acdf6a6f06ee599be1bba4c6f2137820ecd4df0a470fa38c83c18ea09fd056a509be117616bb051882b643ea14c6faa9b9d1be1bba0bfb0fa38219cee160875063a82d641aaa4f0aa837ddebcee9e4907060a975dabf5f1fdb31d75bebe4b0250c738bb5debe2d6e094f044f966ba8f5f1fff060b8365c11ae6dd73ba79c2d4a75563af8fa38219cad5d7daf8fff85d343f3d6daf8b3d879ec10760a3b04338c83cee167c84acd7dcabc197e4aaf06269563c3d4e0da706ed820ec13b61fa70fa395abeee166977063a87f94f396175531a252abe2e9a4f4eb957df2bc2d3e0b9934578243af95f0db30726932bad95f4b2f36a7532be915e) (ReplayFast.packedGroup 6 0xeee18fb98202dd202dec0c770f5b84162a0db35d5075b8729c2bae1046f85c3c17320db30722b8b0375c39ae17470aaa8335c3bce10f59830541c2a2c0106f387e0c1076aaa10fed83914afaa415f0536b3f0379c3a4e105368343c1c8a0db30fc1bf90417520a7904a2b030329c3d8e142708237b49c3655f05d49402b09c30db347b0aaa8371c3534754707638791c2f0e0cc70c36cd36c1e8e186d9aca8351c30db374307238610921717333f7c3861b661fff4fb0838c41aee177730eb821dc2e9ad9610722820db3ec3f761060b824dc186e8f618722ba183eec30d530fffaed842da61eff30eb87afc2e9a44736cb06ed87d6c261d74db0eca84191deb61eeb0b6585e6c20e450bfb7cd8786c2613971b09875d9201e361845aaca855541c3618fff924dc116ab2a10547775863ffe1e8d2083b1585aac2493706a69ed7c2f7dd5618ba682d34c3ae6cdf0f9f715863ffe17cf30eb85d34119dd961f8b0a8584146e0c2f30ebaca842fedf161840082a042dae61d770b0eca841c2da161c0b082eddd0c181618400834243ffed46105369b3ccdd96a8617430834c42e6216b70bbb833dc13ee1f010f84aaf043cee5e293d829704d6f420e65052d8396c18e61673055582fac1436175b0f6dbd18412ea1ff504ee87ffcec8a178d33d485f53e8c30a77323598c03a8c31fff743085adc2eee0cf704fb9875d50c2655f326f820dbd0c31e9344306a1863d2652374430c7ffdf7420b150bdb8227c1bbe17df061f834fc1752efa1346b823b41a1defa1846f85d3557820d0f25a387b7b6f430b6b0bb5831cc12e6175b04ad8c1c412a5fba186ee8354c3ffe61d75d50ac6843d8609c30b6987b4c2dee1eff0f5f87a3c2e220ba90ba6829e58b42097f05769d824106a1f9d0f869699c178e530306ed832ecff2dc5a186b69a25c58ce6ecb24e39704cedea0a5b063982b2c9e6e091ed8d0e468418eeeaa0c8d0c7ffd83421f777d5070687f542aaa10bc485c44cabe0a6d05768b19cdd96097724e39704cedea6897052d831cc15964f37065b7ea876542caa0dd50c7edc1c7eb2a105877aa876542170ed550c5c453101caa18fff85c4531020a8ed950c7ffc1c8ae8a10bab8373c17be177f0fbf82bfc197e59af053682bb414fed8a116339704cdd96689724e39a4dc14b60c73056593cdc183dd8a18b419543c183de8a184ee8254c3ffead210f9e8230c2d860ad7072f828fc17fe17dd051e85bfc2d7eb3210fc19b2bc14da0aed0f3fb6c8459a20d0b4d90831cc128a0a5b067792a141c3ddb21e590a6c8617520a790b88ada039643094506779fa141c3db321926d9feac3d360d9b0639825cc10e60d0b050596dd4d95e0aed2d826b486100209dd0fffab0843f52086905348345c129e174f0be7834bc119ea12178908b3441a160c7306e5ae403e243e121053682bb58c421ecef090db93ccabda1218fc782514d60e0a6d057687b3c12a60c4f06788224cdaf2082b0615831cc2ce60a5b0fad9c83b8c430d0904a9ae40413620c1306e582f2c3f960c730b3985dcc1a16175b06058396c1bd60c0905c985dc42e5a16890fa9824741b99ac218fffbaf041bfe08d7042f87f7c157e0b994de0984a412360b1b0f8d831cc12e617730b798202c1a960b2b0b6d85c2c129608db05b98b3451f820ce132af829b414f2cfc104a2a65039f83f5815aa063f072f8271d7053685c44a6bd97c18fff823bc128a0a790b889957deb020a6d662066f063edaa900f5e0c2e651781abc1857699c1ccabd8bc1840083425c582089105488365c3f2e0bd7070085c0418ae0ba90ba6829e42e226faf053682bb41aae9ec10732a27054d82091b06398262c1a960a5b2e099ea141b060d79359c6270699c292c10b4b826c41ab60b5b0678835cc2ee60af30485b7b0610225144cf60f9b0499c292c10b4b826c416b60cf10bb98242c1811e6c1d560a9b06c252458506ad835cc15e6081117d59dcfc112daac1848d831cc3ee6080b04089a88c1c1192c184a29ea13c5830ddd06a9a3304177a0ad306df82ea42e9a17112703829b587018cc185d4a030589826f2f0536aa404981e0beee260dcabc14daa90141209303c1236171b0639835cc1b9609cb2ab8b830414f2a0c0f060e3604bbc1a0c18bf7b03062e22b540c060c254c193e169f36af82bb414da0b9f5480a09043d06091b068d82c6c2e360c730b39825cc1ae616f306a58372c16560a5b0b6d85e2c18560d2b0b858252c11b609cb1668a35042cf209ef267b8224cda1e7937388387d4b1a838d8154a0955c36a83da417f20aa4050482091b0b8d831cc1ae60dcb04e5a8503328308ef050faa50612a67d0f357b82e943e4a1f590fa985f8cab91a141a607955c51b020a6eff20c200413ba1715044a82c0419020d6f04d88304c179a1eeb04f5831cc2ce60d0b04798302c59a271e4ed20c7ffc1af2cc41166882c2c2e16167304b985fac163682410bef82bb5f8818241b094aa403f883080104ee87c54112a1edf2583837bb9883080104ee87ffd30821f15044a85f7c15da174d3b9f87b7c1bdebd0105576610612a6a9010b41984a412360d1b058d85c6c3e360c730b39825cc1ae6177304058352c16561eeb0b6d830ac2e1608db04e585bac16e6167965c085d34981e3cfb06ed8276d39021fef07119f21b97031fff050f997fc175e4cf70f9287d3491ee0ae4e1c0c2f5c13ee0b5f069f8363c1b660e4554809303c163d8d8184d888f9beb031fff0f94b960417520dfef2c0c7ffd0b020ba90bbf616063ffe655f0536ba6041752085ef4c0c7ffd13020ba90bbb626063ffed18105d487e7ba3031fff05d48235c2fbe0a8f06d98287ded0208ef54809abdc3e4a5173212782ebbed036daf28b96da0719025b050b418387c18020ddd0ba69dcfc2f5e1f2559408376c13b61fa7250498ddc2eb1b281865d827ec14620c310bac85e4411a20b6906ec898ec78059c81860083774e02e083b25bb63206860a0cef0b41826c418260c4d250485d6416d20bc53f94958dc1bf1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb2f05dca684302a31fff6a2887c4410920857066b87b5c13ae17d725efa424415da091705ab836cc1c8a1f8330948246c1a360b1b0b8d91e3c18e6167304b9835cc2de60d4b06e582cac2db6178b061585c2c129608db04e58b34417728d410b3ca6e443d2dd4518fffaae44182e17b70fbb82bdc1beeeb910576830dc12ee0db3072282e641772d8e130948246c1a360b1b0b8d91e3c18e6167304b9835cc2de60d4b06e582cac2db6178b061585c2c129608db04e58b3451a821679065ba6e46983e0800f5c8d875c18edab918fffb3645a7220d636148827fba7231fff5ec885f7d1a220db305dcaca84f2e5bd91c5489875c1772921174708363b9b231f430b6b830fc2ffe1e8f05dcb7845b1c1a591ce48b6644187e17ff528887a3bb3231fff68c887d5c16ee0bcf06ef82f7dbe22177ee8c8f06443e9e0b2f528887fdb8323de910bdb837dd4a220c36ef48c7ffd1d2209ff0befa9444151d8e9185d4a5a442faef491048b65a4618020ddd053caaa44162a0c95054a8327c2e7e61d735976aa47b122f2914548c34fd8521f291e9489875c2d3dd291de48836143dca82916148c2ee52421829186b1a62441b1dbc91b0eb87a4db2219c91858b87e5c2eae16d76c48928dbe9231fff52888215c2f6e1f4f06ef85f7c187e0d3f05dcbf783b12308b523af6624618021fff704882d0410920cd704eb87f5ce5bd9091b0eb8295bc1231fff05ccbbc4417be177f047fb7c4615fe70cf62887bc4618020ddd0fffbec44192a0a95064f87f7c1c7e173f2beb822d4d65dfb11e688acc441cbe095f0fafb3784c3ae0db92cc785a7b6623f5110fa18247c1b6661d70f5f85c442e9aad110fd7836e4981ed960d688c30e4ededcd11c288a3446116a4936fa88d875c8ebe16bf06df82ee50bc1a51185dcaa4438a2361d7065f614463ffe535f0b8882afbb2230dbf05d49575c8c6da911cd08b844522221f430f6b82bdd5bc19111d088b6383c22308ff6508684461802be110ba085bddd421be11d708b78461b660e4526078247b5c231fff4b088335c1b6661d70722ab4832c230c0106d99875c1c8a1f8345e08295c1682475ecd08c28bc8cedea11b0eb91d7c18edca118fff87d5c16ee177f057fa4847f8220d7706ef833fcc3ae98e0fe08c200518220b81051b824bcc3aee8e10bfb6304613ba095369f0822f416c6176304718375c3dee0b3f071eba044c3ae09bef408c22d41b66f3e1053682bb4131e0d7f072282e4c14b60b5b063985dcc10e60d0b04158242cedea2cd106709261417520a7955f0aef842d065c87043796ddc1a3dbbe1868f833c4b6ee601122456af86128a0d1f30c282bbbe7c30b9934578263ba7c308017ef082a043d0261d706d9b8583fbc309dd66f085cf411ee168f56f0d875dd1c1cde1c2f085adc113ed8e104879875c1b661f830722a33030bc3e9e1045a948dcc3ae17835c707a78610020d0947708360412620d3105db824043e0208776c70820dc1732eee106398246cc251) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x94f0ba78373c2f9e082f0617824bc1a5e61d70467a484413720db90fb2823941aca0b8f23af85c458ac20ba9053682bb42fee773f0f67b1884ac01e4d1868487ffd91a20e3106448285c1c6e1777067b827dd8521c8d186848254c3ffef15105a282314132e0b970f5b8353c2e3e1f1f0bcf87e7c18be0a5f06af82d7daea261d7054f75d46116a0e0f05d4836cdf6a2612976a87ed4612360d1b0639859cc1b960c2b05d483914fb5e0a7955e085c441b3edd5104a29dcfc115e5b770f77775461cde09b129027b5476aa20a6d0707835b4ae8e0d9edaa8d38ac15da0e0f06cf8391592a20945053c85d342e22773f0457a25443dddc951a6c5839bb12a32a572dbb7c5474b220a6d40a882c5c3e9e) (ReplayFast.packedGroup 0 0x100209dd0fffb9344170217a90fd4829a41a2e1717051b824dc1c9e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| pos 76 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| pos 76 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| pos 76 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 121, 126, 145, 152, 155, 169, 182, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 63 ||| neg 72 ||| pos 76 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 126 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h85, h90, h113, h121, h126, h145, h152, h155, h169, h182, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b63 b72 b76 b77 b84 b91 b96 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
