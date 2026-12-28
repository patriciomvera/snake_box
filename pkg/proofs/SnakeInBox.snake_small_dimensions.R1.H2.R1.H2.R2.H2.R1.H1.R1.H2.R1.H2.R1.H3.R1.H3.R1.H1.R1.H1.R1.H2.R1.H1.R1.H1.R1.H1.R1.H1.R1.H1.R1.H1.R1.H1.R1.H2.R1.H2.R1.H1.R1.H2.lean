import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(59,true,true),(62,true,false),(48,true,true),(3,false,false),(39,false,false),(60,true,true),(31,true,true),(55,true,true),(31,false,true),(7,false,true),(37,true,true),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(62,true,false),(48,true,true),(3,false,false),(39,false,false),(60,true,true),(31,true,true),(55,true,true),(31,false,true),(7,false,true),(37,true,true),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 25840603750407))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 1187857))) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84023517546408279848181778)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))) (.fork (leaf 128105521160359) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733))) (.fork (leaf 99517816152213) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007))) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255))) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 40136939708425)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 51132727140421) (leaf 59929625501773)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793800333) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232238784583)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61028197523471))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 119311307415701) (leaf 134704738771093)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))) (.fork (leaf 1826911) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 123710025212121) (leaf 141302345490653))) (.fork (leaf 141302345474265) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856716849))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204310192311)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))))) (.fork (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578824383) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4260105))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361)))) (.fork (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4407683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4473299)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4489711))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 1531915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))))) (.fork (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 97) (.fork (leaf 10939834499) (leaf 9866141827)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 122108149311589196837830788) (leaf 123318403422882320981606548))) (.fork (leaf 14698127515) (.fork (leaf 103914386186381) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 64324987412517) (.fork (leaf 134702859460773) (leaf 135802505322675))) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 8657575999)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 136617030250594996665729156) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625468997) (leaf 51132458639373)))))) (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 134705007239381) (leaf 134704738771141))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896928613806145684) (leaf 136903762043093)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (leaf 136903762026649) (.fork (leaf 52232641437727) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 6644326435) (.fork (leaf 139104127590573) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 65427854778423) (leaf 113039213253971786519461942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 151729562420147570182111414) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 17114833147))) (.fork (leaf 139105067245805) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4473237) (leaf 4407719))) (.fork (leaf 4473285) (.fork (leaf 4473287) (leaf 4489695)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4440547) (leaf 4407791))) (.fork (leaf 4456953) (.fork (leaf 4489727) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 136349643374616) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 136351119769646) (leaf 136351522422836))) (.fork (leaf 136351656640566) (.fork (leaf 942139) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 136352864600136) (.fork (leaf 136353804124246) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x10f020f4007a1fdc0fdd03eec37b817ba03dd0eee06ee817770cee04ee807743db81dba06dd86b702b7405ba1cdc0cdde04dc18dd046e803707d741ebb03ae0dae82d7406b83abb83570157432ba095c015d0f2ec1cb80cba1a5d052e012ef87170317408ba085c005d0fcec1f380f3a1b9d05ce01cee1d9c0d9d02ce866702674033b0f4e074e81a743538153bc0538393a0c9d024e0c4e82276009c1f1d078e81c706c77058e018e874741a380a3a191d8247004743c3a0e1c061df868702874043a1c1c0c1d020ec1038003a1fed07f603f6e1bec0bed01f6877b037b40bdb0cf604f6807b43dd81ddbc0dd835da0aed01760e76833b604ec18ed0476803b07db707b603b686db416d806da1d6d835b015b432da096c016df0f360736819b434d814da026d871b031b408da086c006dc3f581f5a07ad0dd605d680eb61dac0dad02d6866b026b7806b07ab41d5a06ac1aad0556c0558395a0cad02560c56e08ac00ad0f9683cb01cb4365b05960196874b41a580a5bf864b024b4025a1e2c0e2d0316c3458145a022d0e160616810b70416001687f341f980f9a1bcd82f300f343b9a0dcc05cde19cc09cd00e687b303b340d9b0d66056680b343998199b813306334119a00cc1f4d07a6c0e98369a0b4d01a60ea6f835301534329a094c014d0f26c1c980c9a1a4d05260126e1c4c0c4d02268213001343f1b07c603c686e341718071bc3b181b1a058d0cc604c6806361e8c0e8d034686a302a3701460e46832340918311a088d802307c341e1a070c1b0df82c300c343a1a0d0c050d0c86c1218021a1e0d07060306e1a0c0a0d0106870303034081b0406000687fd41fe80febc37e817ea03f50efa06fa817d619f409f500fa87bd03bd7037a0d7a82bd405e839ea0cf5813d063d411ea00f41f75f07ba03ba86dd416e806ea1d75835d015d432ea09740175c3ce81cea06750d3a053a809d61c740c75023a861d021d7801d07ed41f6a07b41bb505dac07683b6a0db502da0cdae09b401b50f5a83ad01ad4356b055a015a872d41968096bfc3168116a00b50f9a079a81cd61b340b35019a874d034d40a6b864d024d4026a1e340e35031ac3468146a02350e1a061af021a041a800d43fa81faa07d586f502f5407aa1dd40dd5c0ba833aa09d500ea0f6a83b5606d41ad5056a80b507357c19a809aa18d5046a006a87d560f5407550daa82d500d570eaa06aa8155432a812aa01558795039540caa1a540a55e02541c55062a81150215400ab0fca07ca81e543728172b80e5076541b2a0594199504cac03283d2a0e95034a0d4afc1528052a1c95064a024a86256089400950f8a83c501c570d8a058a80c543a281a2a0515864502454022a1e140e15e06141a15050a808507054182b020a040a800543fc81fcb81f906f9417ca03e41de506f2c0bc833ca09e500f20f72f83b901b9435ca0ae402e50e72c19c809ca18e504720072e1f640f6503b286d902d9406cb0eb206b28159432c812cbc02c83cca0e6503320d328299602641c65063281190219700320fd283e940f48374a0ba580e9076941b4a05a419a5fc1348034a1ea50752035286a960aa402a50e52832901294314b8229002943e4a0f2407250d92c1648064a1d2506920292f0c920492804943c481c4a0625868902894044a1c240c25c0848104a00250fe207e281f161bc40bc501e2877103717c0b88338a09c500e20f6283b1606c41ac5056280b10731706620262863141188018a1f4583d101d14368a0b440345e1d440d4502a2865102514028b0f220722819143488148b809107114188a044408450022c3f081f0a07850dc205c2fc07083b0a0d8502c20cc28261601841e85074281a106a1705420142872141908090a18858221002143e0a0f040705e1b040b0501828741034140a0b0c820482804143c081c0b818106814140a02041c050602c0808100a00050ffc07fcf81fe06fe417f203f81df906fcc0bf033f209f900fc0f7ce0ef806f90d7c82be00be439f3067c027c863e411f001f3c3ef01ef207790dbc05bc80de61d780d7902bc865e025e700bc0f3c839e40cf034f20a79809e071e418f204781879ff043c003c87ee41f700f721bb982ee00ee43b720db805b90cdce09b801b90f5c83ae01ae43573055c015c872e419700973c3170117200b90f9c079c81ce61b380b39019c874e034e7029c0c9c824e402703c720e39818e068e4147202381c39f061c021c820e400703fb20fd981f606f6417b203d81dd9c1bb00bb219d904ec00ec87b660ed806d90d6c82b600b6787360336409b218d808d9006cc3eb01eb207590dac05ace03581d5906ac81560656412b300ac0f2c839640cb034b3f052c012c8716418b008b20859801607e641f3207981b99c173007321d9906cc02cc86666099801990f4c83a601a6786a602a6405321c980c99024cc3130113200990f8c078ce07181b19058c80c6074641a33028c0c8c8246402303c33e0e1806190d0c8286008643833060c020c8206400303fd383fa01fa437d20be803e90ef4c1bd00bd219e904f400f4f0f74077481ba435d015d202e9873a033a409d218e808e9c01d03ed20f6903b40db482da603681d6906b4815a065a7f04b400b4879a41cd00cd21a69829a009a438d20c6804690434e00681fa907d481ea06ea4175301d40ed4836a40b503353c135003521ea90754035486aa60aa802a90e54832a012a70c540454802a43e501e52072986ca02ca406521d280d29f02940c94824a402503c520e29818a068a4145202281c29c18500852082900140fe483f2607c81bc905e480f207727837201724339209c801c90f64c1d900d921ac905640164e1cc80cc9026486320232401930fa407a481d2436901693f01a40ea4835240a90329209498052079241c9206481a49c149004921c49062402248212600481f8907c481e206e2782e200e243b120d8805890cc4c131003121e8907440344e1a880a89014487220322409130c440444802243e101e13e07081b09058480c2074241a1302840c848242402103c1383820182434120a0802090e04c18100812080900040ff8f07f803f886fc417e007e21df1837c017c433e209f001f1c3de01de206f10d78057880bc61cf00cf10278863c023c7f803c07dc41ee207701b7105b8c06e03ae20d7102b80cb8825c700b80f38839c40ce034e20a71809c071c418e204701871e087000710fd883ec01ec4376305d801d8876c41b600b63866c026c403621eb00eb10358c3560156202b10e580658f812c062c4116200b01f310798c0e6036620b3101980e98e0d3005310c98824c004c43c6307180318868c414600463c3860186204310418001887f460fd007d10de882f400f470ee806e88174433a013a201d187b403b440da21ad00ad1f80b40734419a204d018d10468c01a03ea20f5103a80da8e0b5003510ea883540154432a304a800a8879441ca00ca3c34a014a202510e28062881146085000510fc883e401e470dc805c880e443b201b22059186640264403221e900e91f03480d4882a44052039220c91812406244112200901f11c1e200e221b1105880188874460d1005110c888244004478784038440c221a100a110108c38201822041104080008e1fe00fe103f086f802f8407c30ef006f08178433c013c3f807807b841dc206e01ae10570c05c039c20ce102700c708238700700fb083d840ec036c20b6180d8075841ac205601961e096001610f3083980198434c3053001308718418c008c38218001843f420fa007a10dd0c174007421da106d002d0f86680268403421ea00ea10350c3540154202a10e500650e04a018a10450802807c841e4303900d9082c8406403a43c1a400a42192104900090878860e2006210d108288008870e10061081084104000421fc183f001f0437820bc003c1f8770037040b8219c009c100e0c3d801d8206c10d600560e02c01cc10660813006304118300600fa083d040e803683c168006821d4106a002a086506094001410f208390019070d200520809043880188204418210001043f020f800781f0dc005c080e043b001b02058186600260403021e800e81c0d0035020a8101400e4083206048018810440802007c0783c001c0436020b0003010e80c1a000a02190104800080e1e000e01030086800280404030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4911e482eec39f609310f1885a4419a21f510594855043c0e33c9863d821ea479335c90f244f72644021cf496e4c74742fa535c9850387c1c165229c98ede8334413d121c98f9a877a45fe2172b0bc582b2c15d6095111c048b262c9217d50e9a85f24155217f29c64c59242d0a0a850eb4825427e930ab30b598270c2d0a0ceb05758762c2f162449065d8a7c26a93158b0fc58762c1096153b122482aec73e12e4985c987fdc2d663af10a9d8762c2b152249990487a22789315690bda4b1262b020b710be44912617b6153b0b498c12619860ab29024cce242d260cc31bc4c2acc4f1309730a9d8762c117533899e4482f6a471309690f424f6262b021f7104d885f224b133c890b4d4e6263f16084b055d825ca43133c890b15826246d132ff11344c32ac12e6164b0f5d4ca262b1222898b158f2263b162c89845d825ca69131d5305d8492263d0a0ceb05758762c2f160bdb0a9d8236c2d263b098b5987a0c2ff933098b3687ab2461315911e84c73ec12612d098f09823b413252509865d825ca72130b2b0f95832ac3b16084b0b25854ec19b61ebb1eb84a82639f21d789904cbdc42c263c098b15824ac3a561d8b04258592c11761fdb0f9d897c25fe316490bf4877a42f913bf18595832ac3b16164b05ed854ec3d7625f18b498e7c62d6629f18f79825ca63e31f3b0b59487c62c920ca90554825cc12a635d09d78c20043cc217610ac048bc62b161f8b05258762c1096164b0a9d82aec2db63d709fb8cd5c42ff92f718b15874ac4ee31d8b0b2587d6c11761f3b1eb8c5ff42d66357184a9825ca4ae3084b066d4e5c63afa29110a898aac242e31d7d04a18d1c25ce308010630855842b013a71840c87bb411c2159304c48cac43fb534718ea18782a48e3154105d087e1250e30c010b8985db43e1617a1064e87d324f630a790fc282fe42ef133b18b6c82b6413a93db185f182b643c0935b18ebe855e410460a7894d8c20043f160a6b1bf0856025d631d8b0fad4dac62d2626b1929882cea756315d30bfe4aac63c461f0a9958c212c125522b1840c823843dda17d09a58c2c3c17a6168e9c58c312c2cd528b18ec5854ea61631d8b0bf5482c62f860be49f98c259c2af92f31863d8781c165127318fb4830c27663157d0a9e8e8c266630c7b0ffd48cc6139a3d318fed8212c133535319dd085ff24a63084b0fed4e4c616520a070a8382eec12f616670e8b898c612fa3a318ade82bca54631e490ed98781c184e1e67048b8e3441652097d0f7482ef439ea160b05794df463c9209310e7d87bec1776167b05038259c69a135d1867185fca4ba31e490ed9873ec3df60bbb0b3d8281c2c2e0967059482bcc177a097c9168c75e43d093cd1863d85bea59a30bbd05794d346165216e904be4e3463cce09171868c88042af920d18ebe876cc3ac61f630fd782bbc123e1d9f0b9c875643eaa08350e82821142c8e315185dd8551a42a31d7d0ed98594c3ee608f30e9b8283c3a3e0c6f0fc7859c43eaa0ac50b528814460a30c7b0b63481463c9216fb0f038a2042c6127918600875f413320b97055b8233c3f9e16c51c60829e453230c7b05c34c646100216490ac085f2411420be90be84ea462c9216a90f5485fca452308010b5082a8412c934918eea820543ac938918b3382eec10cd309184f9822b241230c0d0f964fc4673c215929788c592412e61ebb0b25832ac3a2217c89188c5e2c15d60a849688c336c6a23084b055d494462c2e391185dd8599a522315bd0a8985db2422316f305794f846165624e10ec58598c3cc634409508c5ff4149a29a1046d4f046100234010b244d04610020a611b504e046185a172c9408c7eec3c8d30118400832043c6e2be097f0c578c3af137e18eec85ee24fc31fbb05634ef86117a176895f0cb7843cc629e11bd0825ca5bc31e9304c98598c73c30c8b04b94a7863cc63d6098f0c20042c9222e10ac08214414c217d11f3087fa42f9122e18b24875846cc23e610be44938616561f2b06558762c1096164b05ed8336c3d76097306458de8413263d618b0985ff25ac30b9d0fdf4d5863b7a0b2892b0c76f43a7a0b2894b0c79243c321d1905944f98617d20a510be84d9863fd21e110fe84e9863dc615929530c2fec3ff60bbb063d8585c3cce24619100825f270c31d7d0bd18568c190520618b2487b24139209729bd0c322c19c615929dd0c2b8c2b252ba184008236c2db6178b0b258556c14962aa10ac04a6862f160c9a98d0c312414921ff11750c29c42a8136a18eb0856024d431d8b04ad4ea86198208909550c20042b1a1d1d0a90827325943178b0bed4d28617760a069250c5ff42b0216db0b258292a41430c010ebe85ae4104615410410855e256430ae305964cc8618021e490ea08e30418f6087b0ffd8550418920a4904d0857c43c621cfb0f7d82eec2cf60a070b0b8259c165222010bd4855f250431d7d0596832b415da16110b5f824c439f616fb05dd831ec3ace0b870641897063b4609789ce0c2eec18f61dbb0ffd855043fe20c489b60c300410f61ffb0aa085fc4189122c18b7d8781c3cce2f409a60cfe0449830c7b1c60c5bec3c0e1e67048b888045e8309310f1889d063c92097d0abe85ba43f520b289ea0c762c3f352d418f2487d543ab23581063d8781c188e094706138245c3ef222010502873d43d220c3505944b10617761dba9a20c2f6c3d2524418b21829e2708309150f5187ee2608309550ff285ed27f030c01043d87fec18920a490bf88ce0618e2154091c0c551419093d8184f1875543bf135818600875f410f60b870fa385b1c16ce0a790abc8208c19060c4304d282a9418e22c818ee28d206197215409240c781c71031e311440c334416513081859482d442a813f018eea82cd4138a1e249380c75142df13b01856e82d7c2efe1cff11004f4063c921db30f0385c1c184e09171100873d42c6a1e35059482bcc3d221fb1059e831a2440330010ed94f00610621d8505024d0062b0217c90fc58212c3e5530018b4587a2c15e5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178b0b2582bac19560c8504b485f22586b15e30b494d0d63c160af2921ac25cc706b1649045d87aec3b16164b0f0d832ac79c927d58bea85f2277ab15f30aa98bb94176123d584008592469aa0a8112eac20dc3a9217fd190487d6c19b615890ec58212c2f96153b055d85acc12e6155305d84d3564eaa24d58400856042b1622f10ec58598c3cc60bdb0b4949d56100216490fff87bd413ea15f50fab855dc18be083f0b1f824fc66ca1e531df2825242e523255152acf2246f4932558f7982d5413e6155305f78de542b12162b0ec58256c2eb61e3b104a4de562c921eb10454832b410b60c5b0f8c85e2c2c961e2b048d85f6c11d609890bda85a4c3ae215d50eea85c1447921f1f0afc82eec3a2a1eaf06638a2563eaa1d5904d2482563ffe3f190ac482acc3c56092b0a9585e2c10960c4b0b5585eac2ed6151b0fed859ac2b5217b50b49858442baa1dd50f0985c14110a17d3055e85ee43a3a09590eb887be43d5e0cc517f2c7c6447923b2904984ef962c9234e50af98554c5dca0bb10ac4858ac12561d8b042582cac2a363ce49772c59242f961fcb0ec585e2c1656091b1e72c5f242faa17b49a72c592412e608bb0f5d8762c2c96162b0a9d832ac13122fa505594ad962bc6175499b2c59242d66153b0e9d82cec7e321d8b0bc58212c165608bb0fe5856ec2a3634650be485f542f6a097304aa82ec268cb1649065482aa412e630658f7185fca40cb15931fd2c7b8c12e52fa59d1c85f226f4b162b051d856242b620b5299d2cea944b4a15930f798f2245e4925a58b2487f6c1876084b0b25824ac17961589045487f42754b164917928762c165608bb0be4825cc2faa3e610af98772c2f6a0c4b0e8d4bc963d960bdb1f3087f442b261ef3178848c9616fa177d0fbe823f429fa0a83118c88a145ee222f104c4856243ae22b8517e2853c411e23a85199c85acc2a761d3b0ec585e2c117615bb10f84bf16100216490fff856047f3215e10bf08325c2b2e09570aeb85f5c186e09370ea48232419ae1f1916628754c6ae20bb1045d8762c2f952cc58fff85acc2a761d3b059d8762c2f16084b04158226c2cb6095b0bad822ec3f96085b0a8d87f6c12e60ce30b498784c109a0abd0656820f417e609ed05d885ed4178a155d0aea8775471a209f10f2b831ec2a3a0b150fa38571c13a615c50af24ae163b060983130c85acc2a761d3b0ec585e2c11761fcb0add887c412e6092d114c82ec2750b08010e8082dc470b122858400859243ffe0add0b6e8577413ae1dd7057b85f3c16be0c3f0abf85dfc39fe17491afc8760c2f0616b30a9d874ec3e761d8b0bc58592c2b161e6b067587bac3f960beb0e9585604131215890650823c42e4209c519fc82ec27ff31dbb043d82eec18f61667048b8918267f309250e9a859545bf31d7911c04d7e67db21e210f6887c647df20ae311bc4fbe63a56164b0f9d82acc2d661d53060f85b143e2a38f90b5f8e3a457d138f98600875f42aba38c1063d821ec170e0b670aa08320c3eb235b091bcc26242b1214f104788c9e417621d530b598c5643a760c590bc58232c10b62a798448832b264f317cb0fe58762c2f161e3b0e9d8d5a270f308010fff858043a823bb91a5c855fc3e322d389ddcc20042c9209950aca82e54199217b50f0d8546c3b16084b066587eac19d6092b053582cec7d3209890ac482acc3cca38689a5ccbdc41312158904d88e1642ee21f71159c8dce63d060ce31d9cc9e242d652b399e6c8cce612a62559191c82aca5a730ae31e6c8254c68722f7110c4895642b120ab304d88e16474731771151cc7dc4647309730be9832ec2f16093a9a1cc30043afa0add0eeb82bdc2f9e0b5f061f85dfc39fe16bf0aae85b1471820c7b043d8749c16ce39d98aa08320c129a21d98ed187f327db308010ac08562c3b1617cb0b15854ec653215889e6cc20042d6631590f9d87b042c963598986cced6452c238d1063d8769c3f4e35589dacc281c3c0e0bbb063d82e9c3b4e35598af6820724ab3153b0ec5822ec6ae131598b5987e0c3a76178b0f6d4d966147a0cac932cc592c18753a598f248781c2b4e0b290668875b258b335610f3e4d1663bf21d78922cc8ba42b3938598b248e4242f913059857682b8c7b313f9995cc85cec1896159b057685732573316b30f4182bb47b3315cd1e988564a6b331d2b0ac44966615da15cd159087a6c4333178b042d4fa66190a0a850f09825424d331d8b1d4cc5f2c2a7632999a4485aca453309550bf94f26669323f4912444d26653c224999688825ca71330ceb0fad8a7843d0920998ec582f6a7e33153b0f9d8762c2c960b2b0e958d8626633178b0b8d48c66100216490b40874c416621ec904e4857dc3fee22489f0ccefc47812361997f8856224c331d8304c18a8662d66321993588564a44330c250f624f06660d20800960cc2acc3b86153b0ec58276a503308010ac487a243e6a172104c24dfa62a3a0c3904f84efa610ca09c495f4c58ac2a561d2b0ec58312c2c961eeb0bf5878ec2b361f3b0f6685acc2b1a1d530be987b14452132e98fdd857ea45d30c7b05334f3a6114a1de49674c7d442a8134e98f9a8262249d308f11d344e3a610021f350eea895a43d9a0aa10ac6826242c561d2b0ec58592c3c761f3b1ab4c5f4c156525698b4d8566c3b160c4b0f1d854ac2e76098905598e9a629e217d29534c20043b1a0aa10bfe826243eb624698ec5858aa70d31d390f6087ee260d30a4d048e856043d1237a98ed882d4a4f5329910b7d4eea6100209c10ae08789416a53da98400822842d420c8492d4c7c84150939a98665833ac3eb617fd14f087a14150a0a3904e182544156626b116844f2a62ffa29e10ae182a12495317290be44e2a616a616b29454c57cc3aaa16b30ebc854ec3b161e6a9394c554c12e53b2985dd873ea56531e2b049d874ec2d120ab30bb887dc42fa539298595832ac3b16164b0a9d87aec2d6626298af9825ca74530c850f32874e264531693135885aca785317710be44b0a61802) (ReplayFast.packedGroup 6 0x1f350eea8d18c13e215d30559854ec3b160ccb06758256c2a3a0b8d0ae18e3225cc71e6b04b58762c2f16153b061582acc2ba61dd304f84d18e1002082b06158762c2f16162b051d854ec171615891dd1c5acc574737a90ac04ce8e7d460ab30a9d8762c10560ceb04ad87d6c150a3ca91bf44fa8e138615d30ee982a1413e216eb0425828aa454708010bfe87d6c11b60cdb056d85b6c3b16178b04258312c2c96162b0635828ec2a760acb043582bac3fd6155b049d855ac2bd60a4b055985acc778615811bd4856243d1208190f9a8bf847d321e650e9c87ee43f320b529011c5af43cba164d122c8e3024f8715ad04a84ef0e6b862fe114e14cf0e100216a1041c8b7225b87163d13064d70e3e6a1dd51d348262253873da91d6187a243a3a17d3041c8886412c93ac38400832842e4223809161c20042c921fff189e857a410321f35055a85fa43bd22b3d12be82a042bc21de105f085f842b2e09570bab8575c2fae0837061b824dc2c021d0119048d10c6e7238990ec5854ec2d661ef31e4c4d10e4d0638990ec585f2c17560c6b05b582f6c2a7624490afc85a4c156616b30bfe8d2642aa608db05d8855642f161e890fdc821ac15d63a289341c76cc3ffe0b7d0541892243c263b7d0ec5820ac3f560ceb044d8596c12b6175b045d83214157a09731ab8827642de616b31ca6874ec1676083d0bc58212c2f56176b05f587f6c2bf215931d7e875c42e12092d18ac8fe6419ae084d04f68557471a20c7b0ae38bbf42bb208590f2b827c414ae151d0e8a8274c17ca1675051a855f44a220af2977ec59643a721fa50a924ebf6125a1d7d1fcc8335c109a09ed0aae8747471a216d7063d859343a4e0b670fe689df63b460c829dbec7ffc3f361d5b0a9d85acc12a61d831b2c495f65fe20b2b0f95832ac3b16084b0b2585a6c3f360bdb0a9d8336c3d7616b3123e85df46ae1247d9bde8598c53e1287d8fb68254260fb097d04de82ca27f7b38d11828826926f7b08010ed987ffc2d261e6314f0825cc2dea1ef504fa8317c107e163f0a9f87cfc2de609f30f668577c2aba0cad0b0885b1412621cfb0f7d82eec2cf6161704b3888044c612f3d8ade825f26e7b150704bd8745a767b0bbb0b0b4acf610020a990b4c8265c2e0221c917f88784c4622172a989ec2004747a09010b80853f43dfa28ac9d1eca3745dba33dd13ae8798c2ac6177d0e7e85a4c43da0bdb0fed8762c1096092b04c4856241362316c99eec20042c921de105f0820dc2c021d0111928a2b42c2636b11fa44bb76100216490b3189d743bc20be10b0087404464a28ad0b098ef347e9128dd840085bd42a021f01047e85bf447a9275d840085924641209890ac48d674136215b10454832a4464a21ed0b098d5242b020ca10b908c17458ba1d8b06758e1742d092c5d8a9d85acc3de637a49c2ec79ac1176381c982ec91242d261d8b0bed87f6c19d6178b042585a142f5629b104ac8ca726b3b0801180e8c474513a383504b98a9b412a63bd5066087b045ada329d8f3587d6c3af229e11a4ec77e42d26389d965085daa513b08010b248a2a4725220491cc485f24750a17710fb88560413822b391a4c85ff42d2620990fad4c476783a1df30e7c8a8243cd61d8b040d854ec2eaa221d851285aca783b383515f68762c3cd6381d8ebc8a07613c60972980ecfbb467da383515f68762c62da3bed86718b22257db153b1cf84cfb63be62c890ec5828ec2a7616b3051287a0c16a531ed8b908560243db37ad126a4fbb6100216491db68e4a42f920b710bb887dc441da1d8b0ac58c5b42b020b7d04e08d2e241db153b122482acc2d6615f3191c4edb6706a097315368254c62da2d6d8ec58786c489217b50bea8e16262db16490595833ac3eb617c914f085f5447112a6d8b59854ec3a760b3b0ec585e2c10960b2b0add8546c459217b49fd6c20043d0223189bd6c20042e021f011b568598c3cc6169305ed87f6c3b16084b0f1d824ac16760989127482aca6d5b17fd190487d6c11b609890ec585e2c29e208f10a9d824ec6ad128ad84008e1342dea352d126a82a642d321d970ba7828bc2c5e31b512da8a4b26a5b08010b24832044ba9292d8400859243ffe24d5064c82a642d320cb705e7820bc145e1d2f18da825242e523fb50aea877542a9e23cd1de685acc3de62a549de6c54ec579b1d8b19e6c22ec7f4923cd9e668564c17b61fdb0ec58212c1176092b059d825cc2b1216b30aa987ac43ca61e4f0f8a8bdd2799b30cd0ac4878ac2f16171b057682432619b16490f58856c415521e4f0e8a8e5343ca63a4d0eb882bb41312090d198c878aa729b16b30a9d874ec3b16178b045d856ec4c9b17f304b94e93615da090d0f8d87c644792084b05dd87dac50e9384d8400859243ffe23d504c0832641532169904cb8765c196e174f05e7820bc145e162f0e978c6d41292172912da8fed42baa1dd50aa789c343b16162b05b5854ec2b1216b30f58856c411521e530f2789c043e2a2b749386c592411361d9b0b2d8256c2eb61e3b045d825cc541a16b30e9d8fc642f160aa91b06c56ec60c9260d8aae8543461b12a0d8fff8794c3de609f30aa9827b43c9e1d15197a8fc642b120ab30f15824ac2fa6178b042585aac2ed61fdb0ad487be42d2615930b088213c3c260cc5055e82bb4109a1d1d0eb88bf9265eb16490f58822a45eea16930f09830b47eea09891d3a878aa7eeb1d711b3a4bdd62fb6178b0bb587be456eb084f0faa833143ab209a51abac331c158e0bbb0fdd8281c2c2e082714b08f7226ceb1e1306168c9d274eb178b042d832b264eb0cad062d87c642c9623c9047582eec50eb1ef906638a254109d3fb58bda8786c2a361d8b04258332c19d60b3b1f4c85acc2dda33a492dac592419520b5519444c6d62c9238b50b59854ec3e761d8b0b2582cac19d61d2b0be4826242faa096906424e2d62c922d350ac4858ac12561d8b042582cac1176151b0be485f544c5217b4969acef54486a1d351e44859242c56098904b9832ec3d76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1599053c493ee41320b2a9c7dc31ec16cd28fb8ed9876ec10f60bbb063d82c5c122e34349dbdc2a8c2ff92b7b8aa085b641349237b863d8245a7af7161705794b5ee19ba1f5d0547495ee122e0af30f338bcf262f716c50e7a485ee3f1615809f3dc28342b012e7b8b9c87e126cf71cfb0ac3824c42af216110bcc8af6a78f73b3d05794b1ee16e215809a3dc792472621db29c3dc312c2a55287b8f468560260f70a270b3d87bec5a752fbb85948deee11a21e3093ddc561c3ece2bbb8631825e2677720bb11ddc777c2aba38ba96ddc974c3df535bb8f4887564140939bb84c887ab2537708930b168578c102620490f058e42470b21e5317f887dc42d66153b0bb48762c3d5538bb9c6085f3461770c7b0e93482ee10ba263b0bb08798475e23549126a4acee16c21661126a8d5242b012d3b8568878c26a771fc705138589c1776167b04bd8281c3df6156717a0498ee45861d6e9d1dc7af415e52a3b85768578c2b25223b9d98825f27877167119ed4b0ee3b6615b304d98202c3a160af2981dc56a42f91203b8ec58212c11761fdb13edc25cc13c6159295edcf60412e533db85ae88f6e149233311c604b76e12f617669aedc9c6c2a8125db8600879243b760a0710edc550419220b28976dc30042f760ac70aa085f0417820ca4916dc7d443c613cdb84dc85d3410c134db8b62878c249b70c010f24824c439f60afb0f7d82eec3f76167b0edd8281c3e0e161705838289c12ce154111008b96c16520c350ef88a7225cb71e490ed985ec458b60869059e8896e39ea0a3505794b16e3b660c690f3e87b547461285b8b6c822342c41205b859e82bca7f3720990ac94be6e18021d7d0449821ec3ff60b870b638239c2a821f590638855e46b620a790fc48318c19ca0c430f5249a6e18021e490458832c4109216c50ffd831ec2df609309c4dc59243fd20be90be44826e79a21e309f8dc32544f212f1b85fd82eec3d8d271b8f24876ec10f60bbb063d873ec49012d1b9530831226a372e1b04004946e10020ceb0fad85ff453c21563170dc96a43d09361b8b318798c2d253a1b8fdc8212c14d5321b8b2487ffc45860add0b6e87b7413ba15dd04eb8775c15ee1dcf0be782d7c3fbe0c3f0abf82dfc2efe1cff0ba482b242f66363304008adcc182616130f098962c5b1616bf135585ff43eb608db066d82b6c2db61d8b0bc58212c1896164b0b15831ac3bd60b1b0fcd828ec2a76094b0565821ac15d61feb0aad824ec2ad615eb052582acc2d6621ab040c87cd4156a3dab06568eeac2b0209511bd485c4415821e890ebc87ee474513bab92748a70c67861f050f504f6ae121a08011bd4857043d120b531df4878924357080104c48562449d22ba29355c2a0c65553aab8f9d8592c3a5532ab8f6887c642aba2a4b1ee58d32c10020c011015854ec3a761f3b0ec585e2c2c96158b0665879ac19d6085b0e958560412a21d411c3c855043e6a162d0656825343ea2171106608ffcc3af21e89063d832143ae2177b04ec82182405708010b598754c183e3ecb0ec58562c2b021d411a1c4f72e3c92087b1ffc831ec3b7a1e071c688872e127a0b289f65c75f43f3616c50f8a8e304504238f9063d85ae416ce0c829a65c20043c420a011f7c8ed2c2d661d53060f85b143e2a38f89da5c74ec2f1608cb0fe58216c195a089113258307c17621e89047885a7c162a16c51c7c4992e3aa60c5918ac4a92e10020c010ebe8760c2d66153b0ec58562c3c1a15810b628788471820c7b043d8749c16ce15411df98f62e3c9a0c8296c5c2bb46b1723310ac94962e191a1ed10f8c88a2c6d163f990666898626d1717fd0fad8762c17b6328b85768564a451708010b5f8cfcc3c420a0105508e42c2ffa1f5b046d8762c2f16162b064d87a242f1a1eb10f0e8f02a5a1715791ad88942e3f460c829c85c2a0c4c161e890e958fbe42c961d8318f84982e3d623c0b0f0e85e344d32089a9e05c30042aba2dc31ff9831ec10f61d271df9855027fe708a71c68828b4127a3a589df9c55742e1a17cc99f9c2004109a089b064d82a6c3b16178b042587e6c2a760b8b04b58236c2d9616eb0b598560453c20a830ec18754c195a3879060f85c443e6a1f150ebc85b14504209d91f4c4adce1002169305ed85f6c3fb61d8b0bc58212c2b161fab0f35833ac1136095b0fad878ec3f96176b0495829ac13360b3b055985acc79661ec30bfe82a0c17061d830ea987ee43da226b30ac08fe6470f20c4d0f9a82ad417a6091d0e9c87a24150a0cc11a2c49ace10020a0105508cf0c176228189e59c7c647e661f430ae987efc2d8a335314e985afa7e671d7d0bfe82a0c3b061d530f668307c2d7e1f150aae85b1471f238c1063d8749c16ce0c8305a6887626c670ae3115187d0c2c261f191219488ce2ba60ab30a8e89a842a75243384008f64c3c420a391f6982a8429e217210fdf8c74c2d7e39d30ec5879ac19d62fe10b424974e2cf609669ce9c5a6c53a70aed04e64c74e2d8a335290e9c249c2f993ed384008e34c15662c190a9d87cec11421d8b0b25833ac3a5634e904c24e34e2ba61fbf1f29824ac10961fdb04c985b1466a60aed0b5f4cd4e3afa1e5d0b268e30418f61d2705b385f343f9a0a4306414f94e18021d7d04c487cd457261d8b05ed8264c2d8a0aed0b5f8797471820c7b043d8749c16ce1541064187c343f46082c95c9c79ac19d62fe105424f64e10021ed110718b78c70262213055985acc13861dd317898762c2c560bdb051d826243d1209930f9a8dea4130a158105c585e2c1596287c9789c20042b160ccb0f3587bac2b021d7915048271415f214f913e1826143e6a09890f1585e2c3c960beb0b1d8dea477521dc09109c54ec3b161e6b17f04d04e197208d9053c4e04e4dc60a850f428270c1566153b059d8762c10960ccb0fed825443eda099296f1c200419d60aeb0ec585e2c2c560a3b0a9d82e2c77461e889371c7cd41312162b0e958762c2c960ccb067587cec156609c30ad68e32241c715e31731875e46746) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35b10abc8bf3c1549372f8aaa8cf3c2f6a09e31e448786a465f0c010f24875f439ea35750fe38309c144e0bbb063d859ec3b760a070eb382e1c3df60b290f18824c416a215410be082f046b62157904d28bf3e18860c829be7c29543eaa084f15e7c578c679f15931c4e87be27b9f09310b0885be416d6176b0ec585e2c117617db10324bb3e3c921d7d0ed987d543ab2254f0b1a878d4106a0b2905038781c2a0e0bbb063d825ec2b0e0cc70fa382d9c3a2e35b10ee282bcc19060cd305524953e3afa1cf51aba87f1c184e0bbb063d85d1c3ace0b87053c8d6c42af21739064187714489f0c4305524e13e2c92153b1f8c8762c2b62398697c7c25cc11760cbb0ec585e2c3c36161b1c874f63e3afa0a070b038781c17761fbb063d8561c3a8e09c70fa382d9c14f215c50bac82fe413ca0c83061182112491f208f0ebe4e23e16960a6b05dc87b82411f0b8705b38b42a5e1f250b0abc4dc3e3ab229e69387c5574476d3b0f8600878c4594e230f8ba8855027a1f16350468873d47dce1e309c87c7f542f69290f8f8582bca621f0a070a8382eec12f616670e8b8d03a741f0ceb05758762c2f160b6b065d8af6a681f223b0ed94903e616e1f55063d8f402601f1db305fd87fec17760c7b0f838585c184e09e90e7a82ef45bef16d505794d7de3ab2160492fbc2cac4d121d8b18fbc2f6c2a7615930f7985aca6def16c51c5b49bde122e205b1c684abde16b21540997bc21a439e922f79cf88564a79ef0b0706344b3de2f1625089a7bc5dac594215929c7bc79243b6608690f6a8e8ec2cf92f7793c48e05a6eef0871052449dde18021db304ae8989c2a8217b105248d29c17f62a61059e82eec3d7a3d7a9f3bc2d6414f12e778ba687ae44cef16d104304e9de3c9216fb0f038beea44ef08d105944f1de2aa63eb7103b85aca48ef15bd0f854e1de4b1216cc943bc5acc3a4a20778e9d85e2c17d52fb78600879243c6209310ba88234443b523b7857685b3a7b6f0c4905248d6de18021e310498826841782154090dbc762c3bd53eb78b0a8554c12aa0924935bc33ac1176238104b985e442de6243712e8878c2496f083d0bf94e2de4eae36d71b9b4c2de3eaa1d591ac04fcde2c961ebb1fd24dcde3c92263705948281c3c0e0bbb063d873ec17f6087b0600824c43c621f510aa082f0416ba0a48931bc792416ba218711ed8c35c2f522c378f7d8974c2af924378ed9833ac11762381054285e44182609730b79878c439f61efb05dd859ec3e4e1ea70b0b8259c15e615bd05b6879f43a7a0a2c9b6bc792444021617048b8745c17760c7b04bd873ec10f61507146bc2ca461af0c010f18824c43ea20c910aa049d5e6aae0b5d0668876f448ae23db05388af9a6aaf0c0111008585c122e0bbb063d82fec10f60b5d132bc312474af0a490af88ba8264af0c010624829242be233809a2bc9ca42d6524578f24876cc11d20935062482fec3ff60bbb063d8585c3cce0af30f1e859f27b2f2c870a9d4b65e198617fc9acbc20042a760b3b0b9d8762c10960c4b130b4ba5e10020bdb0fed830ec3b16084b0b258562c1656099b05e58885a712f0973168885ff2612f1f3904bc4825e3c4215409f8bc75f43b66089305b187d8c3ffa16030ecf85ce4108a154705dd89eea722f08b906414a45e2b1a09cc988bc75f43be215e50f728248c146526178ac582cac2b96159b110bc56046822389b04e6822842fa13817860a82f4c156530178f18829147fcf31510e7d4bf9e594e0a91057d8a04412092be78600878c439f60bbb0edd87c1c2a8215f104f44a79e6b62157917b3858127dcf0a270b3d87bea6dcf1e490ed98311c128e0c270f338245c3ef216050e7a87ba4126a1e7d050582bca7ecf0bd30b8e4bd9e10860c829bb3c30043afa0ad905108f59c190523678674825f27acf1d7d0be687f0c1059256794b38880272cf354911784a59e3c9216170e8b82eec12f60bfb0e838541c16521d910bd8831a410fa0a489a33cc10412e52467860087924434e154105ac8f69c16520a0705dd82fec2c8e0a4905e0878127b4f0ad50ec885ec42a0a0a490f2387eec2ff521a78f24876ec10f60bbb063d82fec2cce1e0705248f21c2af92ca78548824c2694f0a4919988e342714f1db305038581c17761fbb0fe38599c2f8e1cf504be85c2c2a692327853c8d6c42b712d278be0829e26a4f1e490edd821ec17760c7b0e7d8781c5c4f09310f4882ca24c4f1e490ed9821ec7ff20c7b0f5e8781c122e38d1102d82ca2504f2b3b04004c09e10021f6115c34ff1e1566153b0ec587bac2fd62bc78f6285592678f0bbb05038872a7b8f1e6b06758b7e26b8f164904ca82a2c2f6929c78e7882f4c13123aab05594bb1e7df615809b63c578c2bf126c784938749c164e0bbb063d859ec3ace16170f338305c7c0d28c78bb882f5412c920c7859587cac3b16084b06358336c580e1fb899a3c92a41651234784f187be27a8f0abb1cf04b51e3d9e08630600875f4133215990f67879e43eba158705c385e1c17760c7b0b3d8585c3cce38d1060b8d21a708f08c30a9c4a11e100215810a9c82e2c2f16086a9bc3ce2c43f7127878ec58e61a770f090d06564ae1e12c2158099c3ce8c43cf923878400856043dc235878ac58762c2a953987859585f22530f17930fc985592430f1e490edd821ec17760c7b05fd8781c71a20a491e43c5ea416512c87985885592690f2c3b04be4921e3dd617eb0f6282592610f0b290f5e8816a7e0f1feb04b24bc1e118a0cee9b83c200411b60adb0b6d85e2c1896164b0ff5857ac149629069c83c881c100129078ac087b1411e209649f03c75f43eba157d04be8b0ec540f09a305d18320a440f158b128d85602580f1f231dbd4d01e2c9624078b6d85ff2700f1f5b066d8762c10960bdb055d8a0747e2127fb8e7a87f1c144e0bbb0b3d8976c3df609309afdc59ac70f609889cfdc260c158617fc98fdc328c2e4617fc9f7dc7e442f912efb8f6582f2c3b16164b045d830ec7e2122fb8600875f41332) (ReplayFast.packedGroup 6 0xc9ea4f0c20042c920899054c85a643d3209970f9b8333c145e09010b80853f43dfa4bc10b9497384162a1f150aa78793c78ee7ba0ae70d168499c16ce1859e8782a99c357a10f27824f4ccc25f613eb08295415aa084f04b9822ec3b160b6b0af187be2bec31649052789a24591243a117f885f243b1675410b15854ec2d660ab305128a8e42d117d61ab30873d43f8e0bbb0ba387b1c2b8a09730b24822ec19761ebb0ec585e2c2c96153b0ff5832ac156617c904e98ddfaacc367a10b24599862a8a1d45065a8293c109e0ad50f48825cc2c9208bb065d87aec3b16178b0b25877ac2a761feb065587894156617c90f588274c518e0c690aa785c1c106a1739063d9c702af430bc536d059e86106a154f3dd0c25cc19761ebb0bc58592c3fd60cab341050e864d122ff1121a576862d7a1e7cb6d0c25cc11761d8b051d854ec715145a18b798f1dc3c9e08d53250832d43a6a15f30eaa85acc109e153b0ec5910842a9e1d593550820d4486e0a4eb550c73d43f8e0827061382eec3f760c7b04238759c3c8e0b8712a78f27ac94316490ebe876cc90425a210aa79d884e2421d8b05958bfc42f9265210bda857542faa1cf5052787f1c2e720bbb04238551c3ace161705798953c3ab208d90bbc8320c3a260844b290c246c2a36178b042585dac16766120b890c2dac2a76612191a385acc109e1e530eac825c4134976218ed98331c6aea0bbb051a8f5eab44344210ec582dac2a7623470b598e05c109e1e5304e787564127a0c5d04b88fef288431649059585facd04328c70be4520863b6615450ea28293c109e1e910eac8953c3c6a0af30b0b82eec2b0e164705028561414f14bc1a3a0855143a8a1735065a8293c109e58c132e08f1dc5d9e1e4eb2e0cf2243bd641c0bce0c76cc184e091716fb873d2e3831f470ae38571413c941c18b248792412e66f01065d87aec2f16164b176787fac19561e4f0f12856c43e1217c904b2829a42a9e0b290b9c820d4140e3d8f05dd87f1c39e958c1858a87c542a9e1e4f1e3b8b2243b161deb0f12825ccde020cbb0f8499d062f163f06a3a0df104c4824d41055a825cc3d760b150f8a8592c2a9e1e4f06559d5029a83514104b95d5062c921e55164485f243b1617710b15854ec443a1688a8a0c592411760cbb0f5d8762c2f16164b0ef587fac19560b150f8a8553c3c9e28c70f12856c42f9162419e3b87c543c9d7c41bf808293c6436299f35408f1dc3c9e3adf3020874d42be616b30a9d8762c4d6d60419518831ec10f60b870fa385b1ceb02153b0e9d82cec3b16178b042582cac2ed6151b17f888d1c2f6a084f0aea87d54465d75818b598794c3de67e810ec582cac5fe227ff0faa8213c3df250810fb55fa0618020b6b11a38213c3eaa1d5904d2829e4154a157116405aa064d122c8917f88762c1476153b0b598eb7ce9023f5f05a95d2063a6a0973065d82aec2f16084b057588e0413a24080a840c212c2dda408185768e23afe030b0514cf9f402de030973045d832ec3d761d8b0bc58592c2c56153b0ff5832ac2d660ab317f89a402fa0379010b79897445a754d01859d8212c3fb63a60b280c77cc2be62a18bc80dd004156a4100b480c59246f4a09890be48a31c5471410196448762c10360bdb0a9d85acc12e60cbb055d85e2c10961ddb1cbf85bb415da1f6d1c478244c4a7e37a515b285a4ae80325ff1b44859246ffe2c890ec5858ac3c36153b04c485ed4156615690b328be3a6fff397f13ffc2bb42dda388f1a9d8212c39ea151b0aea85ed24bff1fb51518831ec3e8e15c713448f2244dfd36ff9ab0825f24dff16490ef5854ec156609d304b9832ec2f161feb1dbf8793c2b8a1e250ad885f246eff28c7136f8553a76ff1f55066a8213c4ba23ede9ebfc59246f4a09890ab485f2272ff16490f248a8c418f6087b11ef8acfc737e2bcf04278bb3c3c9e3c771cef8b2243b161deb0f0d878942f6a15b10aea873d412e61fc70f5d82eec2c960a07065582ca414d217c89cdfc2ad46d7e3c770eaa8793c5d9e084e9b5fc5924767e084f17678793c3caa2c890ec5854ec2d660a2504b9832ec3d76178b0b258aca4195617c89d9fc578c713d2b3f971f82ad44a7e1e4f17678d27c109d253f9e3b8b2243b16162b0a9d888742b112e3f8b248af3c109e2ecf0f278f1dc59121d8b0b15877ac3c361e250ad8825cc3d76164b06558bfc42f923c4904c44af7e15e633df8f1e855f247bf0a5515e78213c2daa25d11d874e77e5fe208890595886dc3c493edf85b585be42c220930936fc5ce413c93adf85278c86c4bee2ff117af829547ebe1e4f0faa83354109e25d11ee74fd7e78ee26ee97afccd7c3c9e2c9f04278cebc465d335f9e3b8b2243b160b6b0f0d854ec2d660973065d82aec2f16084b056582bac54623dcb063d8749c16ce2f9f0b678e23c7b3e084f0b2a85be42a22243497cfc238479de1cf50aea85ed47d320a2515944f67e18021d7d12478dd9c2eb239d894cfc9c3c613d319f85038781c120e0bbb063d859ec2b0e164705b38291c793f1f79144f4b27e579e349f8af187554713f33890ac94a27e6e1e1d7c984fc30043c922bef1d3b831ec10f60b870fa38571c16ce261f0b1a82ca4140e0bbb0e7d878c4126217510bc28b49c2a81261f910f8df3c465d2a1f845d882641325221f8ebe8793c2b8a3c77062e8273c5eee154f0b9c829e412f209e50b2185f0c19052bef8527897dc5fe2266f0f278f1dc18ba09cf17bb8553c41de3cef0e7a829544ddf24350ad8825cc3c4a21b7045d4f3be3c921fc7051382eec2cf60a070f7d8e20241df0c010f2485754186a0b2905038781c17760c7b0e7d821ec3c6209310bc885844190a1f511d0785504594e084e9337c79246f9e232f0aea8cebc109e3baf053482ca4140e0bbb0e7d878c4126217910b088e83c19093baf8b248dcbc2f9133af8600879243ab226af05dd873ec2b0e1e311653829e415d215a11a93855024d5f1e490ebe8281c2e8e1d670594830d46dce1dc5063d82e1c2d8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41290b318798c106e1e2f0e9f873f4162a1f150acf8787c8a520ab31c0b8799414fe52710ad8876c4508e1d210f90826242c56092b0ec58212c16561eab0bad87f6c2f920a930bb487db4117945298400854ec3e761d8b0b2587eac3a565ac90a9c504a61002164923e48554c12a609f336a496f24a0520ab30a9d874ec3e761d8b0bc58592c2b160b2b0f7585fac3eb616ab0e9587b142ffa1d650b1c85dc42b0248890be4540a6100209c30f3285ff43eb608db0ec585e2c2c56086b22e451f26b3924bc92de4c2c543e2a09eea5e4c200412e608bb065d8762c2f16162b0a9d821ac156609c30f32917262a721d2104c45672612e60cbb2d4485e2cbd92086b05598270c12715ec98400854ec3e761d8b0b2587eac3a561e392d64c748419420988a564cf2243bd572c98400859243a620b310b9885a243e2a1e2b0edb85e2c17d61e24a264c20042c9257490f4085cc42bee6f493ba482c542f6e5a8910305bd2678ee7748a7a4ca1dcee931f150edb55d2610021649204482a042bc21de10bf0820dc2c021d010464972249a926d498f8a8295a9a931fff2a449d224b51209731e3b8554c12aa16b30a9d874ec1676173b0f9d8762c2f16084b06258592c2fd6089b052d85d6c3eb615db05f585c6c10b6151b0fed85d2c2b361d2b0592916242a8a1735282482f4c3ba60cbd31c485ff2a0931fff0bb2873c43e120cbd31c485ff43dc66b89064982bb43eda1f8d160c5ae2615261f2d0561827341219638985be8338c62b2394d0606824b4189a0a9304368244a8b13718906718de8462b2092d1ca65c6262ffa1dd32b4485ed4174a09890f718564c15da7a88ab44c7cd42e121764a344cb6ec80e17a898b7687b82b51308bb055d8762c1096153b066d85accb8220ab2ae44c2c543cad6c8984be9322672220a06ba44c2d14177154898635859ac3b160c4b045d85cec68ad4889b0e882002e1131ef304a98b65c2d2540898edc82c543e2a6ab12c789d42413de0bef0f6287bac13d615eb0ec58212c1896153b055d82b6c2d660ab30ee98fdc2ea13164926788bfc4ac121fc50be2879542d6617c90a9d87cec3b16164b0f75874ac138a17710b4455826a41209c50f75827ac3b16084b0a9d82aec68ad5209840085924a5e21d8b0ac587aac2fd61f5b045d825cc2de615530b59874ec1676173b0f9d85e2c10960c4b0b2582fac2a361fdb0ba58566c3a560b250ad8876c42f920bd50bb88c1042eca09890ba28274c3ba669f10b7a87bd43e021ee1057685b32d3e308010ac085ff412420ce318ac85da4729a1f3d041e824b415260c13357882eec2cce1e7cb578c76cc2c2e1f17148754bc62c56153b0b5982acc184a08650b44533c616560cab0ec58592c2a761ebb1a2b563c62bfa16630f318258c3c5e1d3f0bbe82ecc2b3e1e1f29b89edc42b6a2ff1127d85a4af6e357b105e985e9410ca4371053f54dc6196a1fc5191450dc610021fff2938856c43b620c250b59854ec3a760b3b0f9d8762c2f16084b0b258562c1196171b042d82d6c2a361d2b0ac0828f42f6a09890f30875142e8a090d153c549c62d12092b04258546c2f6a15450ea2833bc2f5e0c5d28388ec3cb0e31efb2fd8859ec127a3f30a838c989c137a3ff8a038c8b0467923b0eafd8c7bec4ba2167b0f1e8fcc2af6308010b2482acc2a761d3b059d8762c2f16084b0ac582cac2fd616ab0fed8d86c2e6a0cb50bb2875c42ee208f10e7885f24709e1581053f85ca42b620b411d78856a42b7e083d0f2e855f42cce5ab185dd88f22d5634c510aa2875142e8a15b50b9a832d4f46215fd0b318258c2efa0bb30acf8787c91623d970559522c62c921fff04e982f4c14fe49310ec587d2c2c561deb058d87e6c3ab60a3b0492878942b6237a9051e82244ea6217c91e0885cac11e26740ba98ca31c2ee21feb04c485e2c17163af11dc3524c62b1617eb2210825942b621d710f1282fac2f161e2b0ac48ebc4404615bebd18c2004eea209ef04a785fbc17de3fc70457829bc3ba60bd3040f91f442d66153b0f9d8762c2c96158b0fad878ec591224870e9585ff449d20ce318ac85604118209c10ac451f46c1a253d12de8c762cd7a31f5b16448254c2ff953d18400859242c560aab2f6885ff411b60cdb1b8385e2c10961feb055d8a31c12e617c904f998746136215a905a085622bda308010b248254c12e60cbb055d831742f16084b0ff5824ec3f1628c704b285f2449d2158104d885624168215a9041e88b042afa0c7b04b3821ec2cf61efb1d87583463e560cab04258592c19b61ebb1fb85dd46100216491e3b825cc11760cbb055d87aec3b16178b04258592c2c561deb0a9d826ac3fd61f8b066d832ac124a1e2505598754c2b621db1310885f2414d228c7044f87c7c2cde0caf0bfe856042ba60b71054f8262418ba09210bb487cf44c4e097d16dd8ec3a98a340511b0d8567c3c3e0bdb0bed8762c2f16442105f5879542b621e24a028c2004cd221d8b0ac582cac2fd61f5b045d8bfc412e63c7704f78253c2fde0bef221082d54bd2217fd0fa18774c15660b650f9d873c411e2164b040f856043a5609b10ac48ebc466a61feeaf48c254c19c631591ca6824b44c3166918b15877ac3c360bdb051d854ec2d660ab304e993c4412a63c770af98c7dc3de609ef05f7891242d2617fd046d8336c2f16084b0eed87cac5fe217b50eea9df829e23164904b9832ec157616bb0f5d85e2c10960c4b0b2582b2c15d61feb0eed87e2c13d60cdb0eb5832ac5fe2621123f085f24fc2209ef2bf0879542b623f010bda5f8462c9252110bda82594ea820ca90aaa823c417de15890ebc8b9c47d324c10a908c77549821621185678253c3a9e5c118ea98774c2ff94c118b2491f842f9257e10ee9980442f6a16650b44856c4bfc20b52b008dd50417de7fe18bfe97f863d0616930ac99df863eda0912abf0cbe3c3caa09eea3f0ca31c113e1f1f04f78754c2ffa1f430ae982a7cabc217b51ebf8ebc466a60c9eaaf0c28942d1215890eb88ebc44046) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab511009b6142aa616b3103b85492db0b4ac92e8c85494170669053e8287ddaf30b49850f07944143d9d4985ac7c88804890a728523429ea1459121d8b0a9d82accfa0a4c05055f51a16b50a7a858ea98ece2b50b349919c492a1615da0992b942c76cc2de609550aa982bcc2d6615bd0e9d879f42f16083d1b065121612ce6d050b3d87d44910b1efb0f185c216170e59f9063d833442df61e30af82c76cc2de609550aa982bcc2d6615bd0e9d879f42f16083d0bd5856ec2fe609e30f2c5f4162d7a0c5d04be5b4162cce096705dd859ec3df61e310498833444bb56905af7c82acc51625ff8a882cebc4643561058f2482d7447b638c10438831ec3ff60c490ef89c8141652373d11005a8162f522c3704985c8163c92087105948281c1776347b0b338cf7a980b15d31c4b5d0161802157904bc85f046901780584988936c39f617f10fa882eec16f63cdaa002c75f4112663f8affcc75f411261f5b04ed85ff453c21f4304c68770c13b20a7904bc8590cc7f30c8306318759c17761f66b6fcc30042d2209911aed557e62c2a0ab2b2fccd264130a2cf70575567e63c92158705c382eec18f61dbb050385bec51ad5ef98ae9825cc11760abb0ec58212c2a760cdb0bfe8228c170616b2b97cc79243b660af3051a856f43e166af1044b82eec3f761cfb0bdd8581c51ad58f98f248585c122e1d1705dd831ec12f61cfb043d8541c9ef31e31186b8a202aef37c790a8759de615a21db32cbc878c42d7a1cfb0f7d82eec2cf61ea70b0b87c5c12ce176d110082bcc12fa1f1d0f1a87c2ab2f31db30568878c439f60bbb0ef38585c3e2e1e33110082bcc3c6a2476ab3cc59243ffe159505a483324183235c6a53cc59243ffe0abd0f3482da42f697c79841a82b442e7216450aa382eec39f61e30a23cc59242cd23c48ac3cc7ffc2ed2171d045e5c1e613da171ca83cc74ac7812164b066187cec15656fb98f2882de414da1ef906168224411597bb98faa875644a9d6bb98400821d43cea44c9299c82d5c3cee093f0f8085bf4fd722ff10595832ac3b16164b0a9d87aec2d6609730aa987c5417dd7eb9bb5c82c543e3d6eb9ac38901c29d73096704be5dae69e7274b90b59854ec16761d8b042587eac1176151b0edc854e43e2a1dd51a3382fba99730aed0f705d2e63b721f1505f78554cbe721dd51bc48799412e608bb0ec5858ac3c365aa8af9cc54e459ee086aa79cc5514168a15392294821ac3e2a16b30bc582fbc19762728a99cd61642d66153b0e9d82cec3e761d8b0bc58212c2c96158b059587eac3dd6165b04ad87d6c117616ab0bb582fac3db6151b0fed874acc47208370afb873f46c362ff10aa282d148a516239a5ec93f64807209c53a1c97224c87174398aa282d14bd9164398400980e4b7925ec9143b876c44eba1d210ac0580e69e327498a01cc20042c921d31059885a229fb30ab53dec976a4cfb317b70e8a876daf7b309c517f88249496314bd9840085924a8b269590b618270c2b860c390b1c9c3642d2642d9055a8bfc42bc20be10acb85d5cda9208570b7c82c942f2e1eb10b84827b42e3a16d7062e941c4761e0afb2fd887eec127a1e911e7b50b66100278d90ac0995642e821689063285ed43be60972bc6cdb52412e630410ed28f1dae1b31d450ada832d4e6b215970bab9b5242f2e0857049287e9413da171d0b6b831742d7a7d18b9acc20042c92158132ac85d042d1217710be492224187a0972b2acc59247e32098904d88f0a2d2b317fd20ac85514168a15b522945056610021db9352c8bfc48a520839126a89d7411821f832d2cc338c12e56a59840087404da9215390eea88b0c12e6304104aa82224164974598b71827e2a8b308010b24874c42e624f48ac2cc20042c924aa936749ba643a620b310b98857dca3321db70e8a85edc2bb217d935e88762c17b6153b05599966412e61ef338448c7dc2d2608db0bc58776cefc16599865d82aec2f16084b0eed8336cffc17199ade8858aaa3331553256487894156a22890b445ba6610024d192d4c8d86c8dd21fdb0e908e86ab5330801298c92c649e32749917f887cac418e084b0e9082d8442f574998400962643a420ca11afd87ee2b13350990ec5831ac504e3840a84cc20042b161fab0ac082ce416c23a3ca78cc2004138635490fec82acc2b02173b05b08de1a96331e570e8a8295aa63315530ea9949a4712d7d19a344825f2ba330ab50444878929a330bd90aec85f648dd208010b249ffa4156a17e90ef49af443b160c6b1c2082d84782215e105f08565c2eae08570f24876cc18d60b6b0a9d8e1042df23817057085e5c2dae0cd70f2e901c439f61efb05dd859ec140e161704b3825f42afa09bd18435ffa61002164936f4858043a925de905598799414ca6bd10ec5858ac3c3616890bda8ea642be63896aef4d6f442a756de98400927a41566153b0b9d8762c1896158b0b359f3a293d308010f3282994d7a21d8b0b158786c131217b505b0857cc73121580a374c2004106e361b05ed87f6c3b16084b0ac5829acf9d3158105b08e102d9d3666936a496f24ee9278e90f8a8787af1d340e917f882cac3b16153b05598270cc1a140e984009b5a413861e652db48c82410723a3d126a85d042d115b698400940a412a6097310c4832ec3a42178b0435854e2dad30ab30a9d874ec16761d8b0bc58212c1176163b0a8d87f6c9cd21dd504b9914a43de616c30b49539a62f6a15f31ab882d4accd315530ea9996a495924da93234989a4a4d309c31bc4589a6100217fd046d85e2c10d609390e9c874846f596469840087cd4156a5da93dd48762c2a760ab304e185ff411b60cdb0bc58212c10d61f2b0e9c874045fe17ba984008592416561fab17f88778417c21d011c4c878e2bb5308013ad4859229b535a8904b95d6a63a6217310f12596a6106e15f71b0d82c5417b61fdb041d8567c3b16084b062582cac12560b3b0e8d8bfc415660a650f3296aa62f6a0a250b4452aa6100216490fff85514168a15b50b9a832d4e592) (ReplayFast.packedGroup 6 0x6fb58b2487ca4112177b599c495852af6b5db52dda59ed62c921fff04d4828f2b76b097318fb8762c3eb66bd10bfe85acc4d6237a0aedac22ec15761d8b042582f6c2a760cdb1d848564ab36b1eb504da82cd4116a15150b0a83054bd697eb58f1e8d29abd6b08013a9a8564c17b617db0fed8762c2f16084b0665820ac16561eab0f35833ac2eb61f5b0b5585dac3db6163b04cd82cec946a0a0105a0823042e821f410efc85b343af267350bfe9af443f05773591608ccc4189167358b2487ffc16fa168d04c687b0c79521ef10f998554416a609f30ad4822f4e7a975358400964d411824a353c9acaf342d3559358f7197154a26a338904c9544d615863876b09aca7c43e6541358f7982d4afc6b2dbb0f18578d61002099305ed8762c2b160a5b0ac08248418d95a35a7b29121467bd4a35840085854182a0915372a8762c2b160b2b0f55879ac3b360a5b0b2d8256c2eb61f5b04ed822ec2b0209ed0f1082c842a4209210e9085b34101a69d504c985f6c2f1615bb060694f52e7ab17690be454f562c921fff0bfe8770c3a6615d304b987b8c2fe60c3d0f1685f2418da3be0b4eac304c83aa48552bbc8303453c141d58b2482d74bcaa1f4305be8584c19860a1305bc825cc185a58790b7985f242e521ee30ac985f6c3fb6178b042585eac2ed6085b059d825643e662347061e8794c115a1611106888544eeaa167127b2829baeeab1e49052482fec100e0bbb0b3d8281c2f0e0b29117d90e5418021d7d052482fec2ff61ffb05dd87eec18f61dbb0eb3855ec3b8e0c270aa08320c39ea33b10b1057956181a17fcb72ac20042a960bdb051d854ec2dc2159304c982c842d9a09830f7182d4c3e660cc32e2ad6e5412e56c55841a9eee298ab15cd1cfd82732a8ab0bcb132c8264a88ab1ecb0b4d87f443a5a15cca42ac5454182a0b0ea82ac54ec16761d8b042587d6c11761fdb34ca8264aaf2b1d7d0ed982d8c3ec60c44adcac22ec15761d8b042582f6c19b63530a1cac79243dd224570b1a82bba9b2b1d7d0ed98214c14a60c1ca2cac76cc181608d50f695a656142609731bd085ff2a32b0ba10aa0586562cb6095b383c5fa563c7a0af2af4ac31ec170e22faa74ac5e843ad976958ebe96a543b6566958600821ec3ff62656ad4ac214c18a61eb2a54ace1842af172959d9488f22a52b1e91043899252852b1cfb0f7d82eec2cf60a0704b38dbfaa92b35b706245925612620afb0fdd824f479ed68958fb482ca2912b174d0589875b2a12b1e490ed49a812812b1e3104988b29c3d223080a78ac30043c622ca7167459c5617761cfb1adb5ec563b760a0718405ac5618021d7d0e7d85bec17760c7b0edd8759c170e09790abc85d6416b20c830b5c85502b22b087b05c3825e42af21f39157b584562af227a904985f85610ba0b9d0b475b8562dea1ef50b665d8562ba66bd0ab0adf494132566158400859243bf21ef90af082de2942b3d0f0e7a89fec144e17510b3d92212b82b166716209a992982b1e490ed982bcc3c6a1ebd0e7a825f415aa166712e882eec3c620a07113b5ff962c2e1d1705dd825ec39f616670a838bd028fcb155d05475ef9639e21764adf2c200412aa15530b59832cc3d4608a305e9827147d6e4de58a9287b043cb155e58aae8577acbcb49e50b5982acc3aa63ab0b4f2c5574157d49e5845182c8c2ff951e58acb8335c2f2e76e50aae88804dd714ee5a01c82cdaedcb1617048b8745c17760c7b04bd873ec10f6150717db54b962f6a09730aa98fadc196617a504e2533962b2e0cd72c7c912142aba30d0bc72c2eec2b0e22fab472d6494d8ca70e58b79825542aa616b3059d8212c3fb67564a7b2c30043afa1db30568878c439f61efb05dd859ec2a8e1f270f538585c3e2e0a2704b388804934975658f7185a4c2b26394d060982bb4107a5e650ed99ec94b1f2448511008ce1abccb0c010ebe877d417ea23baab32c20047e3209891c27876c458f56a658b338259c1776167b050387bec5f6d7c658b33855f2b8cb23090f975b196af4a1d6f0b27963e4890a220104b9822ec15761d8b0425854ec19b616b305598754c2ffa7d050ae985dbaaf4b0c010ebe876cc15a21e310e7d82bec3df60bbb0fdd859ec140e15470f9387a9c2c2e1f170b8b8289c12ce220121529269615e661a50bfa93c92c34b1e490ed982bcc2b7a1e350b8993c943cfa6af10e7a8591472e27b2533bc828b42dca0869161450a963c9260a50f3e876f416527a852a52df49459121d8b05ed854ec2d2616b304718794cae4960a58f24876cc167a160b1e8782ca29e4b15bd0b8982db2ae4b1ed5367059c96f50a7d24a392c79c458b57b258600875f42b321d990b2782b443c623fe706225f49612e608bb055d8762c1096153b066d8b65c15657925848482182b24b0b0519048e59c18021d7d0edc9e8943bea0bf50bab825dc67760c8eab12c7bac17d6151b33e25e896100249c50440858043a021697190d9609459121d8b0aa582f6c2a761ee10b598754c69324a84ac12c554c2d66153b059d85cec3b16084b062587d6c11761fdb0ba5932e4602167c58b248bfc42f6a1dd50bea827142f9215b10a9258f162eb20c82a1e2dea146932278905598b2243b160bdb04c985a4c3eda15e336625a7162a421688a4e2c20042c9215ad302294d14f50a349913c485acc15662c890ec582eac17b616930af19dd14d98a1d31059885cc43c021e5928cc5b3161002321b04b9832ec157616bb0bc58212c18960acb05758336c3ad617fd0ebc8270c7e9209211c645dd163b661e0f2c7c912142aba5b4591009ad162afa097d39a2c78f47461534584008592412aa15530b59854ec3a760b3b0ec585e2c10960b2b0f5585d6c3eb608bb05f5856ec2a361fdb15f0929e43dc616930bf98a784187a092d13258c5642f320a593422856042f921651053485f5488f23dc70bb4827643bd20a790f07967e2d08b08010b24874c42e621524b022c20042c9279850e9882cc42e6208b705bb82cdc7f5a16892c7c9c214890a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb055d881929abb1f65059a82d92aabb086732aec2eec17f5455db644879242d7a2d1b0ff882fc44eee0b28b0aec75f4952a386105a1856cadcbb16bd278653976102a0964bb2ec2cd43e6a4ee4b32ed8174881a786d0b0a8ef34b8ba1ef304b9822ec3b160a3b05a9571763e660cc304c98af3417b5545d8bf29ded4ca021ef30b59874ec2f160beb0a929dd22c0bb159305ed85f6c3fb6083b0ec585e2c10960c4b0665879ac19d61d9b052d85d6c3eb608cb0bd585dac10b60b4b049582cec3a3617fd0fa1906742fca0ab30b599ded43ba6155333ec506763afa1fff368e855d444021617048b82eec18f61cfb05b38320cee3a0b370a8a87a249dca0ab30b599ded474e20ae10f9a82ad419861ec30ae98270c2aa609f304ac832f4df727875200e85e442c220830bb8ed0c74156616b33bda8774c2ba615530bdb87ddc3b6e095d1fc050c762c2a1db7046c8d602da3b541d045a85454182a09150b0a82cdc2f6e09590edb938742dc2358b04c687ddc12ba34c0b70ec27cc16594e1d85ae948747f020a35063d8309c39ea1f550b5b82c443bf1521d8ed982d74f839421daa0e95ed2f83b16711fc0831ec122e7eb505795507616fa77b50f718564c3fb6084b059d82acc2ba659f50fbb5007612b216e1194e900e43e6a3e98bbf6c79243b6660ed0bca87e5410aa095704678297c19be0adf04ef873d415161fc7061382eec18f61ec70eb382e1ce3da57b505be9ebb2e3db1d7d0a8a830542c2a44ed0f8785c7c3bde0c8317cd82ae42fe21ee4bd76c75f43e860c8322768d524ef6a1ee32176c564c3fb6084b059d82acc3d86358b1a08963d289db1515060a858543e1e171f0ef78d04c5f3560ed840085924c65a15e10ef082f842fc215970bab820dc186e09370b0087404151663ad05be959b42b260bdb0bed87f6c3b16178b042585dac10b60b3b273682cd4116a0c150b0a8e2642bf21e5723568295a9cdb77b5184885acaacdb646d35369f234f51a54550ee85a9b619c2786d0f5a82cd4116a0c150b0a82f443cae0a570f659deb41395646daa16961b4f0db1ee33bda561b6166a08b50a8a83054122a16150b708795c14ae154b0ea59deb63b16178b1c4c85eac2ed6085704ac820d42df27bb90bcb58eb6d55a5aad0bfe87d6c11b61d8b0bc582eac16d60bdb043582bac13265e2d059a822d4182a09150b0a8795c3a720a5704ac832142df246ad842b9b1542f2d5aadba0696c32d55b54ad177d8564c3fb6084b05a595ed43d6a1515048a82f442dc154adbb96902b42ffa1f5b0ec587b2c17b60bd104c987ad4bc5940adb79682f443d6a57b4b796c7b2c3b163becbb96c2b8c2ffa1f5b0ec58552c17b609932f1685454122a16e0b196d0f343a7e0b3f065f82a2c945a6a2d3be6938b475e20c8f057185ff43eb61d8b05ed8264cdc5a0c152f16cc7dcfa496e2db0828227a9c5b1f8b05258212c2c960abb0b6d969642ff96a2da606988b2945b0b7d3216950b4c45b2efb0ac98f66417b66b0d0ec582cacc699542dbe4697a32c85b77cd38c685fbcdf9a158b0fc59dc343b16084b0661854ec15766134b7e6cebc478760c8ebbe6de234a11a3af10647963d4787616150bf752f362b2617db0bc58216c3e5943cd840099c3414c616630f318258c2ac61e2f05ff85df439fa0bb30f4982a2c17b617db0fed830ec3b16178b04258592c2b160ccb059587eac19d61eeb0bf58226c3c76085b0b1d824ac14d6099b059d82f2c869a16152afc85acc819a60cd0ae6827343d1a3e7ab066d2134100140cda3a68ebc4604e34113ec68763c19de0b5d2d1a51d36139a44853e82829fc2b1a3c192e7a8763ac69b454d040050d3610021e1f0f62911342b9a09cd36269a5348a9b389b174b85b043fa1694d84009e934ac9a7e4d045085a842d097e4d840085604719215c11c20874e2ac9b0c151c0b87754b8997a4d867793d9419aa4a150aea820d42b3e0c151c0b9713645220a4cb626c2a3416a61f330b59830542fa5444d84008c09c68227f8d2426d4134159a49f4a826c20042d9a08c12f1a5fe36890a7d8d067793d9415a20cd50f189285439f6083505dd8567c140e381730529768414fd7d8d8400916342d9a08c10ac0824843a421684a2c6c200416420a4d1c648e05c3a71718d8b0a906346a923410a0c6c5854b1e97e8da242855f2bd1b7a8d36fa8264c139a17db0fed87b0ce7e97a8d85618330c139a09730acd87bcc1896173b0f995f23611760abb0ec58212c2d360bdb066d9123698aa0992bc46c562c3f161d8b042582f6cde19508d9a08875843f162e9704259bc367a8e1592a786d121412f9770d8ac5940343f15670d8f689a7d4d81a6b0cad86c30347b316b0d85458564c6b163d9905ed85f6c3fb61d8b0bc58212c2b160ccb041582cac3d561e6b067585d6c3eb616ab0bb5858ec16765e550400876343d8615810559957e42d8209c10ae087ad4166a08b50a8a830543bf21d79339a5b036bfea480ca606d1034e81b0ce304c1896242b99440d8bfe8336c10960abb1fd2520363dc60ae31c4b540363b16084b05ed82aecf3e95ff585be95fd41586793504e655fd6dbea09cd0f6182a2c132617db0fed9cfd62f16084b0b1d82cec3e6655f9209a5b7d62d36099b0ec58212c11761fdb3cface784132559f5a2429f412d3eb59b52c7a527d616421f2d05a085602c3eb1e490498873ec15f61efb05dd87eec2cf60a070b0b82c1c2d4e096704d6879f42afa1dbd0ef68b16c16515cf585ae9b3d6458223db063d821c410f61ffb2fd895252b1eb0a8b2bda82df46a9230273bda9940463ee1d8b0595879ac19d60a1b0ecd8296c2eb6737506619340415657375840085924132617db0fed820ec2f16084b06258232c2f56176b042d8266c16761d1b055985acc3d8615d304e18774c3de6155304f985b341182158104ac82484f0ea42751ec0998543e2227d4a13ac59243af216850fea8252416d208910536830b4115978758b2487ffc2f6a0985330a9bed4115a0c2d0536879a41979) (ReplayFast.packedGroup 6 0x179f05ae9dbf42ba6097f0404831245e3615e4a4f1c75f43b661fff3a718294c3ee61cff0eff9738cedfa7a830ae985e7c12fe0809062482fec177608670b5e87a7285c71d590faa82a92b9c708dd066e977f42f7d74e38fff9498c94c660e33fb18565c185e08dd066e90f343d9d60e38fff82d742afd7f63aab187ffcf506099f23b18574ccec7165d063f51d8e3b661fff0bfe95ed43eb616150ec58587c17b6159304b985bcc13c65a6305d75558e3b6608dd04ae83374bbfa7a83064f82afc2ba65fa304b985ff43fde16f30fad8762c17b6159304f1856bcb4c71f5520a18c2da94c71fff05ae875faa4c71e490ed987ffcdf460add0eee82f743f9e1d7f0b3e8799c18f61ffb06249ea0c3d3e08091fc0821fc143e5fa38b0a9f2f2df470c010ebe9468c2b320b990be79ce8cf5061d4eb5d1c5f2417aa3040b9d1c76cc934609730b799568c13ca0a3526d1c2bccf1ca1616aad1c7b1c2b8e0bbb063d82fec89060a48a4d1c31245e361de4a8d1c75f43ffe0933306185f5c2afe41fd3d418267c9a460c4905fd87fec100e0bbb063d859ec3b760a070f638759c2c2e0c270bc39748c9e461f4306618320c1326097305ed85f6c3b16178b0f7582fac138a6802a791c79243afa1fff2bda9208c2c2a0b290b0f830d42bca0be50e7a85c9415722f0eae91c7ffcdc4609bea691c79243ffe1df10404831fc2ba67cbd0b0a8587c7f020c7b0f038309c122e482305945b88e10020c010f248312417f617fb0ffd82eec3f760c7b0edd8281c2e8e1ec70eb38585c2af60c2726e182ca4904675fd27e1856042f622096a411c76cc3ffe57b50b0a8587c11aa1cf5051a98bf29f8708010600875f43e860cc30f619d7f419066df50b6685604101a1e2112ed8550419b21620a6e1c20043ffe0a69061a8579417ca1cf50ae28276414aa1f5505d7825cc13c6159305ed85f6c3fb61d8b0bc58212c10560b2b0f558296c2eb61f5b04ed856ec133617fd066187b0c2ba642ed3afe85b34139a16f10f5a82cd42b02092129ea5830e2c925a830bfe87d6c11b61d8b0bc585a6c17b6093b0ac98264cec867a830be99b90cea861edd04ee8275c2d7e332115d05d50e3b665dfd04b995ed42de609e30b0a856bc3fde1f551fc09050e18f60c27048b8896adc870c9f0b4f9dfb2ec871db328c18312417f617fb0ffd82eec3f760c7b050385d1c3d8e16170f8b82b1c184e7a833cc199e0c12e657b50b798278c2c2a0af32fc18771413de6683065757e0e3c927d83051a82ca4177a4afcb3c1c79242d3e7d830594830d42bca1cf50af1857143eaa1daebec1c76cc8b060af3051a8579439ea08d50ae25160e167a38d0bcc1c79247f4a169f2901830d4c3f9518391ed9ea0c7f4a0c010b4f877c42fe2708310c385502cd071f550eac83292f5070c152dbe56a0e3e860cc304c982f6c2fb61d8b0bc587bac17d61dd33a415320e19b21540ba41c2714dbfa5dfd30415120e3b661e0706138245cf4060af2b841c3004c6061e48b041c75f42ba609730b799dff4f8066703360183122ce070c010f249e40cba060a9f0bf8877c42a826303841085ec45e62248eae81c3004f5fa1ff10f038550418f6082112475e40e3c921db30edd821ec17760c7b0fe38599c3c0e091705799e80c153e1ebd05f88f21c2cf97a038f24877c4146a0b2905d4873d2a40715e50e7a87c942b897c038ebe82924d8070bfb040382eec2cf61dbb0eb385e1c19066803860087e8c2af209790bcc8336411b23eb70aa0832e413dd77fd8ed98327c157e0809062482fec3ff60bbb063d8585c3cce0af30f5e825f2bbfb08cd3bf65b7f62ba66e5d0fdf5d7f610020cc30f619b7d42d9a08c104e65a7f639f66b1505dd8759c70c161fd843882ca283fb0a4b3b868592c19862406a77ec77c4f6f976fd84b985ff43dc63f9b0fad5ebf618021e490ff899df295fb1db3060987c2cc5fb211104b950bf611760abb0ec58212c17b60cdb16cb8264ac9fb08172d1e8268c136558fd8600879242c2e09170e8b82eec18f6097b05fd821ec2a0e0a49062499df62a820bf13dbec5ec416515b7d840087ffc3ba60bd30bfe95ed43f7e16db056e8275c2f9e157f0bbf873fc12ba164b05258cc842b021e210600999f42a820a71052482fec177616171100967d2ccfb5a7d0f24519f618a208510489569f63b76087b05dd831ec17f61e07213ec29241892087105f882ca298fb08010eb0827342b9a1fad0b6087742b0fb08010b2487ffc3a620b310b9887cc42d9209c9045b873dc3dee1df7040787804160215490fa49997416ee155d355e85f94ab7a17150bdb95ed43ba67abcaadedeaf4af6a0cc304e18264c17b61fdb0ec58212c2fd6092b059d9d97412ca17b70e8a876dcef6a15530b595eaf6a8ba321905595aaf6b97a4abdac7c88802e57b0c150b0a85edc7f021db6be5ec574caf695cbdbe1e8264c17b617db0fed8762c2f16084b0665833ac3b360a5b0bad87d6c117608cb0b8d8216c12560b3b0bfe9ccf4d9ea0b370a8a82acad67b0c7b116052cf618f62a30b99ec7b0c13867d3d0ae996d72fa7b0b373b2e8fe9412e615d3349e85454185a16b304869b872d27b1fff065e829b42a2a16b3277287a24121a09f3040c82ab411221e511c47823e47d315a3d8ebe82d9c102e0c8304d98310c3d65423d85dd8759af87b0c132a6e950f41986735cba1ec25342a81543da2ee8564c3dc624990bfe87d0c15860973065d85e2c2ab6171d0fbb85af42c9a4bdd04be8599c17761f270f539af76145a096ca5eec75f42d7a164d04be8599c3cce0bbb063d8759c3a4e0c830e8685f328bbb1db305ed87f6c3b16084b0bf58256c3eb608bb049585ff453c2765d056185b0c136e1f6504b985c742f6e16f30fbb820d42d7a097d0b3382eec2c2e6af1061982bcaa9bb60dd0ac982f6c3b16095b0fad85ff415860cc33dae5837696ba3fa5065d82aec2f16084b0aad8336c2ffa0ac33daec5c74b6bb1f770b5e9157296bb0cc322065cd762ffa1f5b066d8762c1096)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e1b0f958bfc479c96f4ba4f9825e29e970c010f489c8cc10620b5911875ed2e3e7208b920f95ad2e4dee1db2a5a5c5f143d89734b8aa2875142c9e0c4f117d82b543d226a3305c35d52e11260b8704738aeea8a971e490f0382d1c16521635046882912a2974db311005852e3cf62ddb06415f92e3afa0b8705b398f1414f1764bb4fe82a441061664b8fa385b1c3b8a0aa4ad25da7f410616a4b840082bc42eca17690f908554284975f8b05245f12e44021617048b8745c17760c7b04bd82fec2a0e584bb7c582922d09709a1274a5212e140e1e0705dd831ec2b0e1fe73bc557e2ef6261e48b7c5c7924cd2a61fcbbc5c2d9cce65578b841a87b92cf176c8b0f1251e2ee91609450aa287514168a15b50eda85cd4196a16b504db85adccb166cf52ac5ddb944401658b859b93b942c561e2b0e958762c2f16164b0bf585eac17d61f3b2e45879643c4a1db70eac90a2c2f6e08350b9c9eee414f222011d9e8561a85171d65281493972b9170b7d26455b22e17061524a645daf442d65748ba84582cdcfc16708b047a9622eb0fa0b7d0a8a95ed2e1175b0b3d855422ece16088b047a88804b0fa091705be831ece57a57b4b385d6c2c15167b0b8b62961f2b6170a833b059902c18f60a8b3e8585b1484397d0bb95e9742e2a2a0b36b685c30043afa087b05c38749c16ce0c831eb38768c3f9a0b4d0a918550414421e78bf05c26d480155e0b854487ad43d114e0b857682ddaec170aed05bb830043afa7c0b063d821ec3a4e0b6706418768c98163d66be05c5b1471815c0b8594857c42a814c0b8b8687f34a8170b4d0aa05902e3c921db30f038799c122e38d104be878f4127a67f2a005c2ed473c208bb123493b929fe70c7b05b38205cfbe567f3966882ca28fe709e30afc5efce19061f0d3a1e5afce2ce61e73041b857dc6c3624fb17f85f7ce3afa79f3327e856cc3f9a082d0f118750c190579f39503875f2b3e7081917388262293e70c010ebe82ae4197241f3a6418320afde71d7d0fac82364e5660c82bb79c592417b617db0ec585e2c165616ab181d52bce1426168d053654bce63420c00b179c20042dea1ef50fcf87f7c127e15df0b6685a6c1336159b0ec58212c189608bb0fed85cec45ed40f38ed58746cacf15f7384b987b8c2aa6394cbbb9c5d1463c2359704c9931f412255b73ab3982002d6e70b210ba085602e6e73c01053c54dce151a5d72b1b9c5acccbca1553124c575ce1002153b0b9d8762c18961f5b0ba58566c2d9a09cd0506830342dc217fd0e908574c14262c18b739c54843a421764bb39df2f415655673a6f282492cce71d7d05c382d9c491e59b331e2529ce54620c7b043d87fec3a4e0a490624830043c920a71334a85504165217a1050385f34177617ed3e32541ce3b1609db0ee1501ce16225532bfd9c79243f927332b7d9c75f4108615430abc55ece522e1580b3d9c29242ff61ffb0fdd831ec160e1e671c7b831a2c76716153f1950ece3ff60a48bed9c593415395db384b98d264543d4db38b0b963f417761ff105fd83122f3670b0d0641566ce117225c0b4d9c5534190549b385c985e4c116551b3860087f1c73820c26bf59c592c15c62406b759c5cac2f160acabb59c76ec3cf60bbb04bd8561c3fce68b2b559cd01c14954ab38ba6899dae5670c01053d85e1c2a8216b904bc572ce17760bfb1bbb532ce170e0b673859552ce3f8e0c2705dd831ec3ace48b2b459c5d9cce6548b385c39c2ce102e6732a859c2fec100e0c0705dd859ec12f61d670bc38285cce671d7d1c30985741366097904918320ae6670871052482fec3ff60bbb063d85bec9c654d33853c82394194955338af18564c713a15f8bc99c578c2b2651330456524ce3d221796b899d12342b25513390cc85f6ac26715530ea99ded2fc6716b305598754cd0654e338498878c43ea225dab319c7ffc2a8a2fb70477568ce16421580b519c31ece4654a338bc585eaae46716fb04a38309c10620a0505c2873d2d86773450abe530ce3f46277cba19c30042fe20ba10622854d2f0670c0105d087422d0671d7d0ed987ffc13a60c95217e9814c2a060b030eb187d8c29e60c370bbf827fc83fa73d33d418767ae7a70b5d216992b4c3f6a49d30bfe95ed43eb616150ec58247c17b61f550ac98a0743f5d49d38f248574c2cfe0809062482fec3ff60bbb063d8281c2e8e1ec70f33857942b8a08d5183e52b4ef8a615d30b3f82024ee6942d38400830042c9216750aba9f14c198609c30ae98264c2cfe097305ed85f6c3fb608090ec585e2c10960c490595833ac2f56176b0add82cec17f617fb05dd87eec3b7617470f638791c158e0be50af285714178a35f70fd78755413c65a53059a874cc122a1739065c82bbc2a8209850ea08560412b216510efc8ea442f915a53860085acc3ca6167104d29894e19721f590aa05f14e2ffa57b50fad858543b16091f05ed8fe042b260c7b04a3825cc13c635f70fd75814e3ffe49e30b3a855d4e7c65593056e85f3c2afe3b010b0b8245c3a2e0bbb063d825ecf5060bfb0a8385a7c16ba4d93852494c4c189155938f24876cced260bdd0bee9298cf5061e9f3b7e8574c10fe08092f49c3124aaba1e9ca749cd0443fa176938600875f43ffe5c930acc82e64185e22010f0b9ea0c3f761d4f04e382792b92740132c898262c2d1622010b0b8785c122e1d1705dd87eec18f6097b05fd8271c17ce087b0fa38541c14920c493d7e94c4cd6257b13992b87ec416516b13bd4198c4c2ba60a9ea989d404c3c9163138bfe95ed43eb616150ec582f6c2b26097304f193f8c7f0257e2ac89c7ffcf506099f3b7e830043afa1db30fff87d0c2ba60c7f04b9820242de60c4905fd85fec17761fbb0edd85d1c3d8e08670eb38585c158e15e505f28320c15e615c50485856743f4216d30b388adeaa0274efd1b605804ea32a0978a009ddbf42ba60b5d0fff99d8a9fc70caf185b827baafc70c010ae2822bce3823117065c8959c2a8173e38ebe876cc3ffe16530e7f877fcf506) (ReplayFast.packedGroup 6 0xb5d347d87f84102216370e9b820c4440258fb9d9e873ead1f71d7d0ed99b5ecccf61d0305818758c16c61f630ffe8580c15de1faf1f8b9c56c2b4a0c7b043d877ec3ff666953aa583124a5e67832b6bdc20043afa17030f8187bbc18de561b0ae682734181a0a0d264d85604a52a158d138d8e9dc12fe0c7b2b3dc7feca5e5667b8f24888042c2e09170e8b82eec18f6097b0e7d82fec2b0e1507052488bec10e26f8b05948deec3add787b8f4b87e3c191e1e0f05c792af2a0f76bbb064a9deecdf765fbba51d87c3adf774a3b04c795eeaef774a3b0b9b55eee10024a3b0f4b8323c3c1e75bab5dddc8ec9476080128dd85cdc3d2e098f06478783c3e1e75bbab0d85734139a0c0d05069326c2b02158d2cfa85a3aa3770b5d2f5d825bc60f6735aaf5dc30043c926abb2e5d822c42b6e0a4905688826c3ff56abb8f24876cc3bba0bdd0fb7859f415a27e34ae5dc30043c921db33b9d87f8410220a110b1b874dc18ae08310e7d87bec1776167b0f538585c12ce4f3ba7928af7aee771d7d0ed9994ec3a060b030eb182d8c3ec61ffd0b0182bbc3f5e4f0d38ad876f418f624670f9c9d52aca77513b065f875bc15a223db0f1894254bf61513b8400875f4d4761f032cfa9586c12fe15cd04e685634181a0a0d264d85602d477575b367a528eeac366e9ab91dc757418021e490ed99d76c2c821e410b14878a4125217f70507856dc15a26fdb063d8229c2b4e09171c68828b49e4a7e94b7edc75f416ce08171c309c46c136615b30f0b8545c3ea61fbb0b3d8320c134e0ca70f1182c4c145a1d6cbaedc30043c927d5b236d8310414821fe10408854a42c6e1d370b18873ec2df60bbb063d8759c2c2e0817388d51b6e3b6672db04799da54d67a0816b96ddb36c14be0b3f0eb782b44b0e21e30b66dc79243afa1db33fad82c0c39e60aef0fd793c34890a40710abe876f4678e1cfabfadd3d6c119e54b339ad53d6eaeb658cabbadc799c9595575b8600875f4133222fb39a592cf4170d4b5b8b5e85a72e6b71e490ed985e543f2a1cf4beadc79243b661ddd05ee87f3c147e08ff0b7f859f43cce0c7b26595256e461e0830b8adc251c8a960ad50f4882412fcb70989272d85622dcb717392bc55396e100216490ad8876c45891465b841987af415395a5b84008592429e23d88b92dc2004d236705b1cf0822ec15761d8b042585a6c19b615cd04e683034141a685b8bfe876342b01705b84009446c2b9a09cd0606828342b021d8d39ae5de6e72221ea6abcdc20042e8a691b1a089f66ca2365a9b0ae682734141a08a10ac05f66e176a39e1045d87aec3b16164b0f6585a6c19561fd104e68744412223190a8cdc592415c62b21104887aa411216e9b8ae69506c181a4c9aab4dc30043c92751b29955ea6ed2363410ad4ddb26c71360b2b0f958762c1096169b05ed8336ce2656c9bade585f429937158b0fc58292c3b16084b0b2582f6c2a760abb0b6d82accf83617fca04dc2d748f157f1b85be9ac6c3b16169b0a9d85acc12a61d830ae68e62475e16b1b8ac58ebc4fa36159b062585cec99157d1b840085734139a160d143d5d46e19ba50b2aa8dc20042b9a09cd060682834e035691bbc4687b8c7311711b8eae9ef2aa237169b04cd9046e3b16084b045d87f6c40c94e1b84008ebc4af65561b8b4d8266c2b361d8b04258312c11761fdb0b9d82acc99167c1b86618fe9415256c1b8ae685b343d8664eaaa0dc200475e215cd04e683034141a2a690ac05c06e3d1a168d12505806e8bd669fd2d75823442c6a08312df5831ec170e0b673a7593baab7d7088705a38309c122e68eb0e7a876ec3cf60c0505dd825ec2b0e1767254a597aea9d63af0a2f5c7924d3fa5aeb059482b543d2208310ba893bac18f64f4b0eae9daca9dd70c01043d82e1c16ce154105ac92a52b5d71d7d05038781c17760c7b0ac382d9c70c24a9504bc85d64722d74eb9c308c25aa9d73d410ac5593ae75e20acd05259facc3e5968eb860087924b3561e350e7a82b54165208d10ede827a41062764b0402891c28ed708010b2487ffc11020c810540827842bc20be10ae48325c2b2e09570bab8575c2fae0c37049b85804fd5609450aa2875143b6a16b5042b85e5c3e3275ab3c3583254162a6d490b4b8795ca3ca085d2d449db943b66162d0568878c439f60bbb0f9387a9c145a4f25317e5e1aed0d64abd3fd55a1ae19ae6673063d85bec74ee493304985feaeb82a5dab056893d943c6216f30b6a873ec942a0bbb041a8281c3cae60a50f3e85af45eee16d6aed5c767410ba6cf50b4b5d6ae152a69fd1d87878c411a23526acd5c79243b660af33ce085b542c6a4f4b05945faae3b721f19054593cacb1561d9d26e59aaac957a1d5d2efe5aaae2fca1775064a9b5242d2e6bb9309985acc1676084b0fed963e42b2644850ac19ff2ab157552b3f9585dd4192a1697042e963e498557f2bbe9585a5cf8966cf4a795c7d14198a08570bcb9e72c59121d8b2ed982f6c2dc61592a995dfecc18923a5705945f4ae2d8a4abd3a9582174c1d9752b8b629632aaa57452b066b594ae9c561d7ca295c75f4af96662b0bba823d444021617048b82eec18f609271247938aeda161fa30ba1820b2cc571ed10b629ff9471820c7b2fe5930accb96248f368582c242a2a08d93ae5530ae2fca0c9536a485a5cc2666bb90b5982cec10961fdb22428564c15c67fcbaf829ded2bf9777cb064a9572c2d2d77cbaae59972aaf97098b054a85b14e3957bcb9c309f32ab7971ecb0ae582f2c5df61d8b04258592c3eb6099b061d912329b97155d066b5d72ed1ca0a56aae5c7e748b9565cba4e585a5a8b9759f50b6b5e72e3aaa47f304f18d3da93977fb325395c72e4d8e4ff311605872e15221540a0e5c7c9c3d4e0a2d05b65bb2e139a15cd0ac48262413820aa10ac05eb2e2b2609930b718a78295971e4904be856f43b7a6b4b05945f32e136615b30ebe876cc3ea61753064187f4c15e578cb9260932cab1976b3d26595a32e2c921f5b066d8762c1096))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e1abb1bc5a6c1336159b0ec58212c18961f5b0fed85cec2ffa304904c9508de181a3058be1bc2a2c806e3af10a8a8562c14961d8b0b2582f6c2a7616db0ac98264c15660ae316cb500de2e1e0c9535eb85854182a15ef058f82d74d9ea3f8111bd88802d7af71d70ec585fac3eb640f30625820ec2b26099305718304c735217fd0f378330c2d867c790ab282c7ae3af15ab0f0d959e2c3af15450ea2856d43b6a16b50f3796b5c2e1e66d7864a82d74ccf66cf4ad6bdad5c75e217610ac587e2c14961d8b04258592c3e96169b0fcd82f6c2a760b9b0b6d82244156660d7360d9791c185960d7860697d5c2ff97f57854a9806abeaf093305598574c3ba6095f058f83174162a4abd2d1a5ad5efaae1775058a82c7c538e59f504af5f55ea4ae15cd0b4d87a6c2b361d8b0bc58312c3b3608cb0fe58216c16b6163b0a9585cec2b1208010b599c95cb4ae0ae30ea982ab419820bb0ad2bcdea4cb2e08911c085c95e3ffe0a3ca92bc3034141a68572a0d827342b160a4b0ec58592c2a7616db055987b0c2ff96857840085a6c3d36159b0ec585e2c1896158b0fad87f2c2a56173b0ac085ff4131215890559853c43ba60bb104e98257c163e0bc5062e820d42e7224c138e05965e10021fff2a8d85a6c2b361d8b06258562c14b6175b0fad854ac2b0217fd04c4853c42e420cbd25795ea5e100216493e8b854c43a620b310b9882a5c116e0c7704bb873dc3bee080f0f0094c5c16127e0b0f8c85b14b11615450ea2856d42e6a0cb50b5a826dc2d6e16890f1585e2c2f560beb32c59dd24dc8e72c8a98bc2cdc2e320c95204d5f45eaf367a07352385b14f42d7517840083034141a390714f094a1c1472092104c25c45e100216cd32f392f32822f22010b0b8245c3a2e0bbb063d825ec17f615072efd5e85e18021e490f8c9579c2c821e410458832c42c5217f7050782e04105248171d789a46c3a8a1db50b5a9dc1a902f1737064a87e2417f617fb0ffd8201c17761fbb063d859ec108e1d67047d8791c2df617870f18824c415a20b910adb87de42a8a54c720c682edaabcf0a8b3cf35979e16820b2129435e79ec2ce17e50bba83254162a1f15377397b9c854e4ee6af73dda1c191d6ee7bb4387a5a9dcf6367062e859243c921db33293963d43c1e0b8f0fc782c3c3a1e168f1a58855142b6a173531b98543c2a7653730ec58332c16561eab0bf5963e4890a0ad10f18873ec17760a070f9387a9c145a4f250579878f43cfa1f3d0ede9a92c668d6367b293963d43c1e0b8f0fc7855143a8a150f04879159e890a157d2038824f4bf614967ac7c9c59e890a6c3327865859e3afa1db3283385c0c3e061f730e9b9949c3f1e0b5d2233824c43c620ad10fa8833443dde25db0aa282eecb1ea0bfb0b0a829242ce21d1ea233c73ec2df60bbb063d8281c3ff6584aa833c30043c921d7d23538310414821fe10408830442c6e08310e7d82bec2df60bbb0fdd831ec2a8e1d670f2387fec170e65270f4b82d74149216710b2b85854b1ea15450ea28315c3f2e41a7bb538320c11720c452753c2f0c12f176a78bac9becc3c0966a7a79d876ca8d4f1e490ed99229c3bba0bdd0fe7828fcf94e42a7b2938263af94f0b5d053e8599c3cce096705dd831ec2cf61dbb0ffd87bec7b6d48a7b8939829cca4e0c8eb053dfc9cca4e0b8ebf93d349cca4e1e0f22429f4142d1e6d2721e6855143a8a150f27b28243c2de616d5250a820d45eee0b0eb693c7574f1954d2784c5888049e8e58f8b293c5454ed0d45278f9c85d44fc96097905e185912e24f1d7d0ed982d74ef8e1d0305818758c16c61f630ffe8580c12660c0104499c09cb1ea1615060a8247c3b3e1671052482fec100e0bbb0b3d876ec2f0e0ce70631855e4c4a60978b813c55143a8a78c7057787ebc14e2715b199882922ef8f0c010f24875f4dd8e098b110093d1cccf616170f0b8245c3a2e0b0505dd87eec18f6097b05fd87a1c2a0e0a490624821c4df160b2904208300c3c061df10adc9d52add8f23db284a97ec43c620cd1390251b1e17b60c2d0ec58766ad58f1e4911008585c3a2e0bbb04bd873ec17f61507062482fc45c4d54c78faa8a27ac98f0b59054887412f18f0c010aa28751415de1faf38ad831ec10f670873aa557d1ea23616b52b0d53d1e18021e490ebe826642b321d990fe7824bc2e5e0a0304819d52c18f61e0705a38245c440277ed0aa29cd2c2c9e0b290b1a823443f09494784c583374909676b33ead95a6afc8f6e5d04bf5791e9c8e16ccb723d9e2c3cb14e478b4685ff415c6519b0bd682a4af48f0c013da5875f2d48f1e490ed985e543f2a0855062a8755c2cee08cf052f82b7c13be0a290f8c85b14c08e098b054a873d43aba54b2b023c75f4151650870bf2854542c2a0c150f87877bc2e3e0b5d0b388292417f617fb040382eec3f76167b0f638759c158e0ca50b5282d0cfde6087920029a61e2f8609e4a4c3c75f411261d590b0287f8cca0e1e430ec389f8485c576879d789dc1c3a8a691aa343c5d443e721ff10fc283124caba1546a943c20042dc235870ac05f21e18020ad10f18873ec15f60bbb0fdd876ec2a8e1e470fc29e41ce10f1f390aa05421eb1ea15450ea2825bcee0e1f0f064a9741aee0f3af10bb08562c3f164c9b0ec58212c181a7f1b0fa587e6c17360c2d28cd5741e16ba6906b683c320c1172097905e182112ca0f089337d987f8af20f0b59054882812d20f0ad10f18873ec2df60bbb063d876ec13f615470ffd87e14a5e60c490b9c9e0caf40f0801392d825142a8a1d450ada876d42d6a1f19283d859d42aea17750b458262c3d167dfb0eab859dc119e0a5f04b797eecac3615cd04e683034141a0ad1264d856043c620b5d0ac6873ec2df6155f29fdc2eec18f61dbb2b3d5f7ee94766dfaaefdc2d74b0956dfb8600879243b6641fb0458832c4125217f7050785cdc15e6161732ae87e2283f71e490ed998bec3bba0bdd0fee87dbc131e561b05ae82734191a0ad10ab69de6c14f962fb860087924f0f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffb318f92cbca63f7fe53e8f58c7e18026b2f0ebe5f47ee2ce1db2ae8fc30043c921db30ff0820442a521d290e9b830c416ba1cfb0f7d82eec2cf6161704b396d12bc3f0c010f249a07c13c21fe10408828442a521d29054b874dc3d2e0c310576873ec3df67caf056b82eec2cf60c570aae87a9c2c2e096736f75a07e3c924def0a98878a412520c97050785cdc15da17773e57855742b6e0ad10f18873ec3df60bbb0b3d87c9c3d4e161704b3828b4dbdf22013353537be3b667eef0acb8255c2bae0937347282bb42eea0cd70aae963e4975e4ce4bf77c79243b6642ef29b78777417ba1cf704c782bb4f95e1ebf0fb78557415a27e35053e50bbe3c921d7d0ed987e5418aa0c7704678277c3e1e0aed3e578797c12de155d0568914bc3c620b130e7d85bec17760c7b0aa38759c3a4e5ecf0fc28320c18f20b0d041654dbe10021d7d0ed9941bc3e060c5305298594c101e1f8f05769f2bc2f7e1eef0aae82b443c621cfb05dd8281c3d8e08673517825fcc6e6153b0f9d8762c2c96158b0595874ac5fe256652c37859d42eea26df0bcf82f4c39e2168930ca876c4b465586f8f249fa349e1a706f849e8d582a0df68e50bba9debc9c160aed05479cebcd77177af8ed982334ee8a6bb939d7822dc2aba4966a5d7dcd149e1973af84009f2bce1ca672538d785acc591216250ec58552c2c563e191df887d043dc22ff134e25c6be1002153b0e9d82cec3e761d8b0bc58212c2c96158b059585eac3fb61d2b17f885a4cacca15830fa08578c3cb17cafa1e28554c12aa16b30a9d874ec16761d8b0bc58212c16565624a457c76cc3ffe0af50fab855dc159e0c5f041f858fc2a7e1f3f057695794b1f244852da25acbe2b323f1aa597c5dd4440223db062499c542c2d7d2f8f24876cc3c0e1e6714b08777417ba0c7ca297c2b44602d792f8a9d9046c1675692f8f3682e443f8217cca897d119c6b6d612f8ed085502825f1d8b0ac58b9c2bc5f14f505ba928bc18f9762f8b8c832541891662fb425830028c5f1e4904be833a4434d6a2f8b5e9f6ca945f7ecf0f335c8bec2961540a917c281cc79e1e06a117c7caca85e3e10ae17c76cc119e1fcf0b979368aa85f257124f2590be4ac2097ca217c311418ea1e44ac17c7b2c5df61d8b04f18b222a05f0c7b0e938218c17997fcf8fad8336c2db61d8b04258592c2c561f2b05259f96ab79f177535e7c23d444021617048b98f3e17760c7b04939bb3abb9f30bb0f335b73e2c7a150d0ff65d73e18f6091711009902a8b9f089521255e73ea8160c82ace7c20b43f9a0b0d34d95c73e2a2a16a331795873e16ba088ea0e7c2334abc97ecf863d97b3e3a4e6ecfb2958923a9d9f0c3d0bf95db3e4af61db2ab67dad2c546166cf8ffd977ea8d9f08010b2485f443fa209110e888bb1aa59f1e073bad58b3e3ffe1db9064a9cd3ce99e157f2ca75d33e2c92764f27a782b742dba1edd04ee857743bae14f7057b8773c2f9e1fdf0ba496bda9e9f080135a79f7dc19321d97065b82f3c93c16b4f8fab820fcda9d734f8b2487ffc17920b4f0fcf979dc2ebd6d4faca79d93c829e08e10a98832dc2aee7a16aca7c7ffc3dee082f0b1f8563caf367686a0a7dd93c949e664f3d4b87514c5e5764f84478583cfbed664f840085d84949e7a970b7a9493a949f0801064c92782a49f08013d4b87bd411fa16cd35dc87a6c94661e58aa27c2004a71e16f50f7a827d43f3e1fdf0ae685a6c3d36159b0ec585e2c189608bb042d85cec73c2738f0b5a85acc12e64b8f8f719b872e71f3fa51ac554e3e10021fff32478226419321d97065b82d3c2e9e0ccf0ee782f3c105e162f0e9785b14ad1d518f8ebe875646b621579053c8320c2e720c43332555a3e3e324a8f0bf285dd415160c952e4752a3e15164abd2947df23c2a2a38b70b075f23e6dee5c8fa4f08583ad91f0c010ebe9931c8a4e1540b247c7ffcfbee1fd70f7b827dc185e175f0faf878fc2afe1d7f3d87830342b9a169b0ec5822ec73c25f46bd87d003c10020c010fff9683c2a8a1d450ada876d42d6a08ef05d79983c9476561b264d8563c2b9a09cd064a828342b020ad10f108563418fe165d2233999f4c3960830b307c7ffc16324a3b0ac75683ed236720f0ec59b03ae41f08bb1cf09446c2b9a09cd0506985dad81f08010b4d82f6c2b9a09cd0506856043b1a17fd066d8212c157639e110325003e3ffe0945056282314175e08ef0af18e01c53c26df50f4985734139a0bdb05069ebdac7ef16490ee491daafbef16492f3b82b742dba1edd04ee857743bae14f7057b85f3c16be0c3f0bbf873fc2e920a8b0f8c96bdaddef1dbb043d82eec18f616670f0392b2af5ef1d8b30bb56bde2d8a59370f479e5dcd6ee4abd0a8a9c5dcfeee08010ae687a6c2b3676370bc58312c3a8a15b504658216c2a56172d1d5085622feef0a0d3dbb85a6c3b161f5b30bb85ff444664576bdbbc2734dc6e4576b5bbcebc42b160a4b0ec58592c2a7616db0bfe963e47602151505598574c8aef59f50fdf5e5de15c60c0d12cc997ac165971778ba282064956d617784008562c3eb6685aaf3bc59243b727a970f4a826542b2a1d9505ca8555c10ee0a770fa78217c3abe08df0b6f82d2419921fb32e9b85d14ef6e0cc505578578c162240730afc82ed416d6176b0ec585e2c2b1609cb27495dedea36e0b7d057183034e76e341105458fe6c2b1573b78400908dc2b9a0bb50b4d8266c3b16084b0ac58576c2b961fdb0fe885f443d260911233e85602a36f4337047082064956e09b5239b5bade140e1e070a8382eec18f6097b0ff382d9c3a2e711aa55bc2004d16e169b04cd8566c3b16084b06258562c2b96152b115887f441312091118f65a2de2b9a09cd2a8d9506c141a2a690ac59b8dc54221d8b056182f6c88aa1e92a39bc54542f6a1e1b0a8d8762c1096158b04cd9506a866f170f0b8c964daba6f1f190b629875cf86e0a8b211b9a4dc2e1e5937864a8e2dad26f15153b1b85734139a0a0d371b8257c957a59f4b71bc2634d566) (ReplayFast.packedGroup 6 0xbe30bac87813018343bf110093efdb68245fecfa0c562c3b16153b1a2b73d0611b2244f0abc7dd0614e21620dba0c300418924d9305d0856e34e8316e30efc82e0c4c99fb41856a8281376830aed23b576d0618021e490ebe876ccab7e44852c7c873ec15f61efb05dd87eec2cf61dbb05bd8281c108e0bc70f1387a9c3ace1f170abd82c1c3c8e1dc70b5385c5c144ec0416f20879f5648215bd0ede8320c15e60b290f6a8264554821d890bc485ec4f00a1cf50aa08b9dc2a69de418f24875f43b6617bd0a9e874f520820af3059487de4126a23c91cb88af9c17121d89064185a4514821cf4d520c74f492fe0c68c520cf6c450b609d4d920c79243b661e7d0ade876f415e60b2904c8925fcb6fddc419e6d8320b38830a8b25277b10615166bf31b0d82f6c2fb61fdb0ec585e2c1096158b0f1d858ec12560b3b1d7882acc435616b2d420c5925af021dc90f1b91dac15da0cd6c820c79243b6617bd3ddf7010618021e49066887d448b7e0b290aa0874f492fe0c6906108cc243cf9d781d1c082ff418e61ff705dfa1e06151649b31724854ec3e763f190ec58592c2b160b2b0e958bfc413125a5b28df68e063aba80010aef85afc16ee1e5f0f5f876fc2f7e1ecf0bbb8777c151616c522ff830043c921d7d22429c214b1f2ef010bdea0205090215410ea0a720417761cfb0663824c43c622ca7186b858442f820bc1066882b442b5e0b29263f82dbc2bc6160714139f2bc3f761fef0f4387c5414f215791ad8856e4800a0c43054187a94134a0ae5052a83354e5f20c131a4e85a4c12b24a330bed67206140e1e270f9387a9c145a0c5d0f24b920419a221caf240c75f4839671bf0ab66120618021db30fa8878c439f60bbb0f9387a9c83960a2d0ab685e843c7a093d057982c2c479180818f24876ec4e360bbb0fd48f423de031db30f3e856f43b7a0af30b79ab405f6020b6f3e5787fbc3e2a8600fd80c30043c921d7d0568878c439f60afb05dd87eec3b760a070f9387a9c3ace17170aa082ca4145a4895064182a0ca949ad018600879243b021d41748082b443c621cfb057d82eec3f760a0712ed82c1c8e4a0b28f480c200498fe0b6f1cb39f2bc2b021fef0490874843e2a1f590ed991214e10a58f90f3e855e46b6215bd0ede9001415e60a830b79833544ff615d532fc618063b660893062e82afc890a70852c7c879f43e7a15bd0ede82bcc2de60ad3066aa90043c621cfb057d82eec3f7608470eb38791c2dce17170fbc9531c3c166fb3040969006180217910fa8855044ff61dbb138d8d49c51f615d505dd85ca42b5e6fb3057382c5c5375a00186009ec543c918001baff853dc3fbe17b3054597efc75e2158b05258762c2c960bdb051d854ec2db616b3062e87efccbca0b530f418ca2aebff62bf054582bb4e39d45ff862e858f418021e490ebe876cc88fe44853842963e4ab7e1e7d0e7d82bec3b7a15bd05dd87eec15e60b7b04fd8281c3ace0b07054385a9c2e2e0b290f6a8264458b661f52dbf879c412e217e30641855043db2174d1ad885ae43ea20b153c9253dfe2f6a0b5504b955dfe106a4b7eb3bfc5ce48eff083504f25edfe15720c82adbfc85c43bc609aca5bfc79243b6644852c7c878c4942a1cfb05dd8281c3e4e1ea7051693c9415e61ed50b058b16292ff1e490e9e82ea458b5617f8b6282a54b1957e7f847a88804b1f61630a73fc7e843f99767f8eb38320aacff0ad10f18873ec3df60bbb0b3d87c9c3d4e161704b3828b4cd4d7c7f8fb694154ece56c7f854a8b51a98ff22c305b75d1fe2d660ab33844825ca88ff1dbb043d82eec18f61cfb0e8382a9c2cce1e07048b972fabf7f162d37dfc2bb4a89d4fbf8f24855f4621e642eb3dfc550458821cfabddfc74f42a7a0b290579858d472e2287111e450efe2c2e76e505dd97192db7f08010afc82b043df155bf8498878c48b7f1f5136fc5e6fee4660c7b05c3926fe16ce518eb8dfc288c3e9951bf862e879fac37f5a5b04c4506fe2d667615055957afe917e16b30aa9825cc59120abb0f5d8762c1096164b0b1587e2c19567e5ab15fc58b4857f0aed31fb979dab97f1e7d0f24876f4165209910b188b16c2cda1ded1cdd5a2fe2d8a4f3ea45fc54ec3e76384f0ec58592c3bd2158b0e95959929e7f1e490fff928fc3e320a7505ba854642c320b1904ff877fc2fae1fd70f7b827dc185e1f5f0b1f878fc3afe0b290ac782bb42c0e1e0704839f2bcf5be09bf0fdd831ec2cf608ef04cf8751c148e0ad1333985ce42ef21f84a51fc7ffc915e643f046b875dc14be0a3f0f1f82cfc197e0aed2f32590fe3c921fff246f827fc3bfe17d70feb87bdc13ee0c2f0faf875fc15da09bf21ef85d74192a44672f67878c418f60cd10f03938ccb9660b28a1efc7ffc2b1e7caf047782b443c621cfb0b7d82eec18f617470f638779c170e15c53d6f8267c162a7c79041a97b3cb3661713136f8297414657adfad448d15c2a761d3b059d8762c2f16084b0595856ec2a362ff13a6fc25cca9bf16490aa9825543dc617f3061e9ae8a91bf1d7d0ed99557c16060b630fb1853cc39e60c370b1b877dc2fee0aed0edf85574eabe0b8f3e5782bbc15a2452f0f18859d4dabf1cfb1a50961baeabf689f0f245557e3c921db304499787cba3e7e9f234f85e543f2a0c550b3b8233c13be0a290ab982dcc16ba0aed064a8797cbd9e6907063d825bc128e08a70ad387b9c13ce0a2d35cf85af42abe63730a9d82cecd33e1d8b0425854b4125a1f5b0fed89e242d26155314f082a0c62b2264b0ff185e642c0a16aeb5cfc75f411267ca7041e9a67cc6e6155f0b26825b43e26162305e187f3412f2799f8b93825ec3f0d699f8e9d85e2c2b7627890aa98255460c97e9f8f24876cc3bba0bdd0b7b87f3ccd3f0c953e5351a7e16ba0c010f249927c11620cb105079d8bc192a1ffb15308d29c18f61fbd2a4fc78f4ed9d649f8f24875f48e3e1f03344fc325488ce09310f18833443ea225db05dd82fecec5e0a491adb876a44e35471f9c60831ec10f6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b50576ba6450322c990f4c8d9b5c3b1da991ae0aa030393230801054982f6c3fb61d8b04258562c1256099b37656064675e2158b0ec582f6c15da0a92f748f52445e0e0cef4348a64443b1e3af10ac58762c17b60aed0f4961a47152217e55548854543b1d9a918f7c9b6fc12b1aa91aac5a924592218a91f148bb1043b1e0c95208bb2443c523080172488763c15da1e9305ed87f6c3b16084b0ac582cac1256099b17f89bb2ba9230b050545b1243c92316955248c5b14928dc4919b0d82f6c2fb61fdb0ec585e2c1096158b059587eac19d6176b042d824adfe223af10ec785b153221ff118b24a14442f5e0ac54d88b6c443b1e2ff14388826242b12316d0554822a415da08acc388c2cd43c2a0815458876c462d2a4946cd88ecc44192ac91149888880316230a851a8d874e366231d8f0a8a9441326231617048b8545c3a2e0bbb063d859ec12f60bfb0ac38591c16ce0a470a8387de4a98e1e1f0b0a977ec45861d8ec288c5b15022289110ec7a6446192a4947255eb244615da43ccc488c59245fe209890ac48c5b4155208a905769e4cb02230b35045a9b6fc720dde118fffabb0413fe1dff0beb87f5c3dee09f7061785d7c3ebe1e3f0abf875fd34c216c50fff824cc15168961790882c6561c1f2118fffb004414aab0e10fff82c25b822161f05769e4bcc765dc118fff82f143eaa0baf2fdf856b410021db905769446c2bc658f50ac9b1984166a0bdb0bed82304181a1d8b0bc5879ac19d61f5b3a8b85eac2ed60959330a70047a1c21675787082c243b725fbf0ad687ffc15da511b3c97963d4c7660c150b0f8267d26c20c7b0b7d8311c128e0b477ef0b8f843ef217790b9c82b443ab2e92139b978f863ffe9ae1047782b459581fde18600875f42b0e1d870bc382eec3f76167b0edd82dec3ace157b05638201d13c208d90fac927cc190615410ba685fc43ea20860c4f0c20054dc2bee10f1085fc43ea25287043082304191a16ccdf70c2004180215410ea0831c4a50e1f890590877c42d9a25db0406858834dc30c01065c8550418e20ca5067287e2335c31fff72708276419720ab97a70855e4800a0a8337d99a0cc2c0a0baf0af18e01c2b26c6610bfe8a78417b60acd28397d38618021d7d046c87d64e45de4e18ebe87ffc12f20a790b21900143ab21f4305d78578c700e5e5563307c3863ffeb0e1c8708563ba1c3c0e14870c545472ce3af12fdf703863ffe158f2fdf879243b661fff05769e4bcc766161f2c7a83054133e9d61041a830d4146a9361063d8781c188e0947048b82ca43ef20af30b798ecfc6b760baec9b0c5dec16ce1d7d1ac08be6c11b217f10fa8b71033ac31d7d0449873d43f8e0c27051382eec18f6167b0edd87b1c3ace08e71ac08be6cfde608d924f985fc441620c62c4b0c7ffc2fca396770b0832542b1de1618fff8ebc5c1421f15058a8bfc42c3e099f059587cac917e5a890ec58212c17b60cdb3a3f799863dc60ae32ed971986e22e46c70ac97e98610f6ba6185c382d9d7b819a618fff825142a8a1d450ada876d4196a16b5047782ebdc142bc60e130c79242a32161905946f1863c921d7d5030829d412ea15190b0c82ca4140e16070f0396bac17761fbb063d8561c2c8e1d47043d82d9cd91ebdc104219001410460bc31ad887fe41089a061cf9085645e74216750abab670411260ad104189692c39f60afb0b7d9ac5417761fbb063d8551c3ace1e4705c38239d91826c8f37d98318c3ff235b0f9d0fd2857d420ad10600875f43ffe08310e7d82bec2df61efb358a82eec3f760c7b0b3d8211c2a8e1d670abd8791c170e0a276460873d43eaa0bf913d88587c6b6217390f9c8320c133e1541052196a242c429f417e60829c42b1dbea18f24876cc3ffe1fb50b1a820d43c6a099f5210831ec170e0b6728c78587cb5129f417e608563dd94208310e7d82bec17761fbb05038585c160e1717059482bcce66617e30b9e8782c17da0c68f650c30042ea217851f3b85503e9431e490ed9876ec10f60bbb063d873ec2c8e1fc70f038245c106208d1059482b5439ea1e3505c282bcc2fc60904f050c7ffc192a1f15058a8563c2c3e8ec104cf67c86df7e0aed0568bdc842eea62cefb90c59243c921d7d0fffb24842cea157544e0876ec2f76087b053d879ec17761fbb063d859ec12f61cfb0ac38331c3a8e1e07046385d9c10621e910594829a5d2421739045c8267c3b8a0c836c608587cb51209730aa997dcc2d660c3d13c3854ebd2431f850bfc829e39243f1217b109653be2431e490edd85eec10f60bbb0fdd831ec39f61fc70ea38781c10621e910594858d5104279c0fb10c30043ffef8210b1a820d43c6a099f5210831ec2ef60b87185b8587cb5128c2105038581c17761fbb0e7d8751c2f8e08310548855043e727e4b053c92acc162617f93a19630863b66bbc10418873ec17761617317e690862df61e07048b966abf043d021063d85bec168e0c273ce0820c510431cf50b89820141489d0218600875ec2ef60b8705b3af7050f820a070b038241c17761fbb0b3d873ec3f8e1d470523820c439ea0a91384389ec30f83bbc169e0820c377830c010f2482a443d221541059487ce42be24ab33f2574f0639f61efb05dd859ec108e15470513a77037b8309793d23855e33b830c010f24875f439ea0ad50594823444f627a470f9c822e42a820c8305488290dee81d9c18f24821ec6a4e0c7b0fe48e9db13831db31d87873ec15f616fb05dd87eec18f615470f2385b9c170e6c8f0ff99941b5d83162d5e6090afb1d83fcc12d44a7d036d836b450ed975b063c9216170e8b82eec12f616670a83825f4e0de157ccd60c79242df61e0727bc72b06106a2e7ac560c27641802087b05c39f92c14f21f4305ac8825c2a71fcc19d7897afb798309d705769f7db39831d7d0edd85eec3cf60bbb0fdd825ec2b0e0cc704e385d9db1820c83055c9a61c12f1d8c1e7a0875f3318315150f077a306180209a10f18723063afaa0c10641822e43f0a442f043a93a9b4183) (ReplayFast.packedGroup 6 0x9a313d6f856d42d11d1f186008748c3f9a1da10fd0878c44f520978df78c324412620afb0fdd85e9dede1cef18416828842af1f6f18b86824f43fd9d6f19160831ec170e15c70e9387e9c14ced8f155789425536e1eaf1a14a8792355e30c0136e79b57c3c620931717885c358ee1e2f18600879242a82a0010ad082d442ea20bbb0ef2829e4165238a70fbd830141721d4f186008748dc9e3082d0fe6825e42af21fa1051085503b1e317e5043aa1dc4140e0bbb0e7d878c4126289710e9182a2c162a1f150bcf8747d1ee2b1513d6f87bbc3a8a4071063763dc618021f9d04bf826743a9a1dcd0aa0b1dc617820a1cc3b8eadc41776eb7111e4a6dc6127a4d94f5b8d42544791ab718e7d8599c5e818b71864aa45c411eab97146b882924a25ec3718f24876ec10f60bbb063d873ec3c0e1e314ad8824c31ae31e4905fd87fec17760c7b0b7d878c41262e8c10fb48976b72e30c4905fd87fedd2e30bbb063d876ed358189718600820b43f9a1fc13097645c742e216c53b9a685c774e2d6710524a99c4149216c50f248d6dca12a1efb0594859ec19d24eb8eb38c7fed2ce30c7b0b6288b034ce30a0705dd873ec2d8a35b6dd38c76ec7222462ecd38c30043c921dbb05039702b14e30b5d23f27c9c63ffe09bf052e831fb24e31e490ed987ffc3bba0bdd053e875fb78e37a9b6998771c74f62f650ce38c7cac7136f130d638d4c7c3aea52cf063d87fed6ca1d4718eea85d9328e338c1063d821ed8f61c4718f608243308e31775110088deccce5d8718f5e825cc2cfa1ee30aa9892db10e375cf7838c30043afa087b0e9382d9d4aa21fcd041682c342e1a79ceefd8c59243a6a17d50be493b3c12e58fb1b7a5855e3ef630b8705b38923d4aa26f4af3d8f99842b25a7b1847a92af38f631d273ff2bdd43f763177528a56eec62eea4116edd8f2b4411161775047a888042d161e8b0b0b8785c122e1d1705dd87eec18f6097b05fd8561c124e1e87043d82d9c2a0ee5b10b76ae2c5a16195b18ed49a253cb63dab105c985e4c10e60c73053987fdc165e08bf057e87ccc2a760b3b0b9d8762c10960c4b0ac582cac2bb615cb0fed8566d9d62c651732882efb9d6317451c4d9ddcdb2620bbf173885e3d4aa20a495ee0825e44142b740ed58c20042c9282b10e9882cc42e621ec904e4822dc12ee15f70f0091e2b85630819741860ac7b96217cf061f963e3b963f4b10f17874fc3da2c6517328856fbe96398b10aa285d157162f8b1315f82dbc3d9e76e4fc58c8becd79db8b18600a22c43af998b18600875f52162d0b14458c77d417eac65167a8742c6b85e58f8c858e7cc43e9e085f2efd85c3c103215156898b10c33e63d3312bcd9a46cf25e2e712e17b1b45ce626bcf054779cc618020a49062497e2dd662248f52a882084c025eb31b1d987fbb56635e95441872cc63ae209d30b9c85d94113dd331b48dbb4c4176a39e1045d87aec3b16164b0f65832ac8d9ded31d9188e26d9a630b2b06558762c2c960bdb0f5d88193ca631e1b0e8d8762c18961f5b041d9eb2bb263153b059d8762c1096158b7368624c610e267b2f898c572c3e5646cee898c786c825e9c30f098c59242f6a0bd50be4825cc187a3064ef18db9cc10019e318400859253462158904c4823c42ee2158104d885f2416561d8b0a9d82acc2d661dd33068668c63a56164b0f9d82acdafa216b2f918d8d347b31b231b48daf0c43b161ecb05ed91b3c2b263f3706556f0c6165608bb60e8670c63c36151b0e8d8762c10960c4b0ac5824ac3b9609897c1885623886316490aca8d71bf06308010fe885f44198231ecf418c545523a21688e418dfb3d10630c270f338e34412fa1e490ed995b3c5462170b197b7ff46713646cedfe8c300410f60b870e9382d9cca56154152a8939fc3cf1d7d18ee99c6632fa308010b2482a2c458691d12f5f8562413121ec10660826c533a21d8b0595879ac3eb617c905bc825a42ba209cb0ae58772c1796178b04258312c2c96176b060d858ec16761d1b061d85acc15664479384485d54e8b237a8cce8c59243d96fed10ae8833b412d21d51375985f2323a3162b0e95941e44ee1c1d1a3678fe945df5fed18400859243d96162b0fe885f442b1209890454833042e4209691e0879b46165615cb236771b4618021d7d0efa82fd42f9a1ddecd68c7d143addead18416b75443f99cad18f68b19457ea208b70fa785f3c3c5e0b2f7e6898c7d3181fcd18edc820042d8a0a8b1c60831ec170e22fb064a82c543e2a1e0f0ea78253cd7727adf0ada85cd4bd7eed510e908548532a2d0d10b59988441565d0d18a9d87cec3b16164b0bf5874adb2a24e5cdfa8c30043afaf6510efa82fd59ea31ddf0b628e2ebeea30c010f24876ccfd1a4f0d0ede856f415e60b3d05948281c17761f7b0e7d824c43c624f1534976cd46105a1fcd61a8828842e8679cee1a8c30059aa216790fd085503baa30c015ca8875f3daa308010fa088e1b9aa31d7d52a8820b43f9a16790f86b95462a460c82d2a8d30cc3af9c5518abe825f5f2a31e3d1d1d6e5463c9a7bf2eca8c20942d1199518fad8236c3b16178b297887fac9cb9b1518aa29f2bba2a30c95058a87c54151e0c9f0ff797afc2b6a7adeef28c7e2c6a229f40f728cbb3c3eaa1d590f489e6fbeca316c5298f6d947ad82b6c12644977ebcca316c53f678e3038ca31fff0466bae443b260c730539878dc2a6e1ff7060782cbc3dbe08bf057f85ffc2bfe1f190b62bf14750a217e5762885455e0a1ec51c62885454d9ea178ec628c88042c2e09170e8b82eec18f6097b0a8a8585417f6087b0a8385e3c8b9e151ed428d2af4a63e87817828c2d742f1db0518400854ec3a761d8b0bc587eac2fd617ab05f596dcc2a3e1f150eac87d550f22220112a7820d4173e29870eb2832842a7187918b0b8245c17760c7b0ac3926fbd7231fff6f088298c2cc61e6304b18558c2ce61e73041b828dc2bee0bf70f178337c3a7e1f7f05ff85df439fa0bb30f7f87c65dd2209450aa2856d43b6a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154105dd87f0443a5d5a9860087925e0e20c7b0b7d8781c3c620931066887d44165225db064882eec2a8209270f3d87f3412f6176752a8706a616ea1f752917b09837d530c490524831c43f62c371338aa69c31d532ff10fce82cac3b16153b0b5982acc2ba660d0c354c2f4cf7c9faa98edd9957418920a495d38823d586e1caa9853e853d418f9f2a9840087e7523a239672cf98b9c5c951c2a98b5e8593414fa5dcf0be6772a671f6a550ce54c75f43a4e0b671247a95442eb23d8b0fe6752a62eea6bb8ca54e29c5b761e4a98a78a5f442b01c4a98466be2a309530c951b7b7e2a63ffea8a90b17854fd5d8209fed454fc2a415dafd2941947c2a741520973045d8762c17b62a3ad054c278c3aaa9f296794873dc179e9b28cf94c7ffc3dee082f4d9473ca610029729064c85a6415da33cecb94c20042c929b290e9882cc58ca2c2b1699482cdb3653c6510f76a9924b05e159355e494235e461d3298f76a9925fa52832905aeb6ec306536e1504007f4a62d36203b04cd774a63afa087b0ffd82e1c2b8e0b6717cdbe4a51f6217f1065c85f0c6b623ce90fc47e4a63afa087b05c382d9c5f368fb10641832e44881f1298ebe82e1df4c224413aa5784a618f616fb169d704a618021e490458829242e6dde298562874133c531e490b0b8745c1776097b0b338541c60f9d6298f76b63232c530c010f24876cc11620cb10bbb82924694e2d1b576082fec173a0bbb047b8585df2a1d2298fff82b7413ae1dd7057b85f3c16be1fdf061f855fc2efe14ff0e7fba0a5705216beda14c31ecfa5e52ceca14c53d416ea1f753f679f4bb08531f1973287e0a639e23f66dc14c5575b0531f194438660a610f6f7b0f414c233500521e8f0b8cac0a3e0530b5d6ee46c0a63da2a0297664beec59991a0298ece85a8d8ca180298f68bff262d469a48dfe4ebf2493ca691b1738ac8c35f931f5b066d85b6c3b16084b0b2587b2c3e560a4b173891b3b0f93fdc90bdf7ef26b22a0c00dde4daf3d9061dbc98f248286412320b28d5e4c2cac3e560cab0ec58212c2c960bdb066d87aec93ca27dac1e4f94c42f69fdc98ec982ffdb191ddc9f6e485a8d4c91edc98f24876cd79921e950bca87e5418aa174f05af8337c3dbe0a29054585a8c192a99c9d0e4858b4fbee0b9d0aaf8c5ed63930c2728d9831ec14e243b2d0e4c23d55d820b9d0aafa0b242b5a16bd3483829f412de083d73d882f6c2fb61d8b0bc58766c10b60c2d4564876ec17761cfb049885844679a08acc564d4bcc3ff60c7b0b7d824c49e2a16113c9985abb0593166729fd8799b7993f4c96e64eeec5d9919cc98ac5a71c3d9930c950b629b3d399932d610b51b6ec3e9931d7d0ed98298c2c5e177f0bff87ff42c061d730499b0323b193bc7118fd87d6c19b616db0ec58212c2c961ecb0f958292c6822ffd0e064c5a8de2925e7705ce859fc3c920893064a999f56f120bfb0bfd87fec100e0bbb0fdd831ec2cf60a0705e382c1c150e17a70af38309c3cce178706738318dba92093d059482fc4137a097d0b3a88f23ba93ed49047aa6b03da931e490b3e85b14137a157904bc82ca410e2d9490e7a831a44bb674050f9c854d3b2930c01056a823548b2a1ed9051085873e293163d6f2485af414fa16670f3382eec18f60a07064a99b3bbc93e6490b3f6792615ea175706678297c147e0b3f0bef85a8c173adbb0f324c2e755d81a6498b2487724106e1e3723b56e92684fa1e48ed24c7cd4e9bd9a49842ebae43d4931d7d0ed98764c10a60c5305298594c126e080f0e9785b7c3e7e1cff05ff8200daf1217bf4024a51242d8a16a3632882e74fc8d9449860085dd411ea16a3632882174173a1f8f04bf83124bd26446705fd826f43c62093105dd8219c4bb61da104ce601262d8a8d710b51b194410ba0b9d0fc7825fcdcba17755bc4d99f4a5e5d7898f24a2dc43f1ea4090eb8af4251b1209270e9382eec18f609fb05038219c2df61e6761c4befc4165208f511b370e2618021e490fe4a12241342e8c10618823d43f52157cc6c4f6a258b1216c511609425418f61fa74db8716263c92c9890fb4833a412fa09670b3d87bec69b5c98986008792416520a070b038781c17761fbb063d87dec39f616670afd821ec12fa157d6344876042f4209a1746085f3418620ac5620471a2618021e090aa08227477e5da898f248222c2cea15750bba823d42a2ab48905dd873ec174e1e310498ba3043ed28c8905948581c3f7615fb0633a122319131e490ed4a6dc369131dbb04fd87b1c10cee8897c44a1226d45e1e08fc44c3004174209e5351782423d11308010b248792414d21f690674878c415f616fb0fdd831ec158e0b876d848788414120c0904bf85e7c3f3a38174d18854ec3b16158b0595856045fe217c904d885a23b6130c010aa0bf424fb66097f0a8487e74cefe09e50f77821e42a8a7caf05528747bfa13cef106006f42618021e490e91b04242aea1775047aa14243f921f697df8878c5a3e2eff133df61427b212092774b88749bb2130c0168f8bbfc42a821dbb61b88d49c17760c870ac38331d3fe21578e084c30043c92aa090fe4ba8243f9a17a14b0482eec39f616670abe87ea53411960984fd8976c3c12089d04be8259c2cf61efb4d04c5b141261ea09cb388749b54138a090b62befc314130c010f24820b43f9a17a1560482eec2cce097d06748227416521e0919748581b58130c010f24876ec140e15410594babc43f822730d204c5b150811c4098b5682e4308131e495804876ec17761cfb05d3824c44e361fa90ed48307360130c016b788222c2cea17750a8aa8fc56fe21541394a88b6b3fe316a50f6c7bfc618021d23041687f0414426114dbf8dca54180209310fe082f04143a5ab105d37efc6180209270a938749c17761fbb063d85e9c2df61e310498a80043f82c770d1f8ff7c587e31d2741f8c31ed3581fdf18600afbc42a82d1f1186b873ec15f60bbb0fdd87b1c10ce17a70af285e7d36e21eb104b88747c129a099d04bf87e7439e2) (ReplayFast.packedGroup 6 0x8d30bf7a9f65cfb36ec7064769f67adb2f2d91d788bfc529b1bbd98600875f4c2fe159913c86af66100216496b6c85ed42faadfb10be4825cc2d061f11061e8f6042b52c471055667767bf6217b4f6ecc7d3c10be6eb72c376376610020a814b6c8335babb308010f40a5b6416eda5d9eb6c87e74c37e1588fcecc5555cdb1b9d9d598afb6553b2531ef4ecdac545a75a9d9857aa5b643bbd89d98b95822ac2f160c4b0575875ac45a1a1d98600bbb643af981d9a4f28bac43c35bed98600875f57792eed98efa82fd47175ced9eb6c85d142dda08195fe475b663b9ed228cb6cc2335c9b1e6d98f888db1b4db372336f14831ec3c8e0b870fdd829e415f60827041885e1439e9f2d98ed985e742fbe465b5e6c855f43fda16670ba98f1eb79b31db30f1e824f53c520af2d66cc7ffc14aa1f5505d787514503a9a90ca6cc2854fcb5e4d98fff824cc151616a377ac822643b2e0cb705a785d3c199e1dcf05e7820bc2c5e152f0e9787c650952160f0a8a821742d8aa7b125277bd663ffed22941ac8764c172617930539878dc2a6e1ff7060782cbc3dbe08bf057f85ffc2bfe93590bc785c658ab217450f76beba326b31515042ea1e043e32dbb0c1acc7ffdf2b20a63051b82fdc3c5e0cdf0e9f87dfc17fe1eff72aca00a43b1de5598b8c87b458ab3c6510eceb7323f2b31e490fffa00a578b2c259492cac5641252ec5904fb6c5663c921db30fffab9643bba0bdd05eb87f3c147e1d7f0b8c85b14cd3dae598fffbb1642fae1fd7061787d7c3c7ed259632882c643b3a0b9d063f85b14192a667d2233ade2417f60bbb0503bc1a3a4b317456b14649663ffe158f04c7bb16384b31fff0eafbb1642ebdbc598fff873dc3deeec59ef7487c643c921db371cc87a542f2a1f95062a8255c3aae167704678297c15be09df051487c3c16bad05904a282bb5bb91d059d76082e742abe1d7d69cc85dd415da99c90aa28751412de16af2343aae643b7617bb0f3d82eec3f76097b0ac38591c3a8e17673683a6e662eb26fb30b026ae66180252f30aa085fec50227906e9ccc32556392735af1ccc75f5dc3209450aa2875142e8a1735065a85ad58b32a1990b8187c0c3a6e0a0f0fc7abb043b3a8b70e2ccc75f43b661d0305818758c16c61f630b1b85fdc3ffa160305c7abb043b3a0c9538136866618021e490ebe876cd96321df505fa87fd411ae1d77042f8300c3c060c8f6328875bc135e1d9d064aa7924d58ed1e970f4aec6591321e3d049e82bcc3c6a1ebd0e7a87d542fdef899764cae924165208d105f88c03bd9330a070b038781c17761fbb063d82fec18ce754b3b1782a7413b2cb30fc4cc5fac3fd61d8b0bc5826ec1976d870e44cc79241126167d0f5e826f5f6320b29050382eec17f6158705d387d9c14921fed063187ac42ce21e530abc85fbc2f320b250ef58762c1176e9e8fd8cc7a451261bb198b0b8745c1776097b05fdac7a39633d469618ca8c65c632dcc90b4ba0c63c63309e1418c68c662b2e8318e18ce68642e6d83198600875f54a32159905cb8280c12061e0f6dd883254173a22fb3aa5a17a42b9da5198600879243afa9e190ff08204418221e97062b87e5c192a08310e7d82bec2df60bbb0fdd831ec2a8e1d670f2382e1c834d9e19d3d894c7bdc33c6190fc787a5c171e1e0f0b9b8323c15da16c553d8a79a38c33ea197a0c85fdc141e0b5d4d0cc32552c51ea198600879243fc208110b1b874dc16baaec105ce87b5cfcfe16c50b18af0663b661cfb0f7d82eec2cf6161704b3b1543e833ade95da0a906412ee085f540c69067f0321f4f0576bc0a3f033a819045b9382d8bd2aec0f40ceeec558e1a8198600875f5c7d20883059f85e0410820c030f01b58a58ca21d9d4f2483254112616c570f4b47a4787638c1063d87fec2d0e098705c38239cea96ba4906248318c2a0e08090abc825ec2b721ed90e8b9ab1c67be4c14f1f4c2bb55d821d9d0600875f4192addc90acc824bc4f21ade98ebe85c0c3e060937040785b7c15da0b5d43e4ba9238bd31d9d6ee4617a62f0e0c7b0b3d8781c100eba48f4f4c76cd7492150704bd8745cc5f9b1e98a83ae923a3d31fc760f48309bc3d316670f33b07a617760c7b050387fed7491dee9866b82a3c3b7e17770f678777c2f7e1e5f056b85c642d8aa7b1064ab53a52951fae9d07487ccc2a760b3b1acb8762c10961d614e647cba63da294e904fe857f43bfa16630f318258c2ac615f70bbe873f4176615bf7fe485a8c3b1eee916a74c7674d9e994e98400a23a41932152f0b6785a8dd1d21515042ea7103d1d3160f367a87674a51d88e9fbb485a8dfed20bfd0ffbbf14541d31d9d042eb77242f1dff69ebb4a3da4111e6cf55a348767589521eaec7b4c2174e39df76985df8577daed39e694db465da61802087b05c385b1c14f209a5065c855c42a819b69d4b4a35a42b5e1f550eacad1a4151e151566b48748dd2d2353b4418873d418f633af05c385b1ca12a4d32e6b4ec9a5ecd18d69fcb48748c93ca1f5b066d8762c10960b6b055daf1a3f2d35cf5054785454a63ee9698eceaa10352d31d7d0b9c820d4942a08d51d3b831ec170e15c77d30bc4a414f217c30b9299dfb3cd316a3576087675bb9259f53f0a7d9a63eaa1d597e34873d4186a1e490abc8c67c2b0e1d87059482eec3f761e9104238791c3ef2fb40d934c7f1c184e0bbb063d876ec3ace0b8747d87f1a6106a254ede34c75f4e10a367b0abc825e4177608d9055c9d9fb68d3240f16a0751a63b3aaec0ca34d08f4198de4698aaea10a348d3846960d4a6ea308d3ffa96c34a50a510e1d8698fff831fd9f52c1a90b62a0fc4bd9df0698600879243c620931066887d4443b5c069863d8781d84c1ffa98edd879ec1776097b049385d9d8f51cfa98fff83254162a1f150ac78267c2c3e1f9d3d6f71ea63afaa5510fe6820b43c9a79b2cdd4c5935fb5216c561d4876ec3cf60bbb04bd8249c2ecea5510fe670ea77b527ecf0b7d7f6a63aead5a8ded4c30043c620931066887d444bb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff6b6cb3ea537520c7eed22c30043c92de850a98822c419620ab10b58878a4196e157705c0820a42c5a1f190499a91142eea22010b0b8245c17760c7b0fbd873ec12629ca905c8691163da290450bf2858542a2a0bb70b9bb04a44d3617fb0fdd823ec158e668305c864117af0ae38552c2b5b643b720c950f8a85cdc176e68bf0fce823dc2c9a7d051c4892d6baf0bd6d924f287d6c19b61d8b04258786c13761f2b055da9614192a1f15058a85cdc176e1fb749c2cbfc57cf1e385eb6cb34c5230a17372b3f856ddcf620bdb0bed820ec3b16178b062587bac17d61d1b62c2a96175c72d984e2c2f5b643e2a0bb7611c8ce23b30b1d7d05c38749c16cea5510fe6820b412f20b0d72a86461610920bfb0ffd82eec18f616170f33adb03bd0bb6854a14aef242eeafcb8e742c21ed35098e859c60b72a5e971b685863b85d3c18befc84f342c7ffc192e09570beb858b528525bcf4a3866a163a4e0b676a426aa1618020ad50f489931c92b5b2858f038241c18f6167b05b38923d4aa27ef2fe42fe2143d7eb9790b338799c17760c7b0edd8759c3a4ed485d2a8b32e4105a1d755fe887c34da15f8858f24876cd05721795062a830a43cbe808504b787d15360a1f0f0b8c83255c2525ecec042c2c15860a1f0f0b8c858b418021f0f064a85b14bd9e0c7b0a7d85bec128e09310f18b68e414920bc179fc82e43360bcb790582b0c13560b0c010ebe87ffc3bea0bf5052f828fc3c7ea3058f8cb3d43860beb790f68a5de55a0a162d5c7c82a2d9a09ad05866fb60a39a0b9af95a82b6de510e1b5058600879243b6617950fca8215418aa0c290ab987c642d8a5ecf063d8545429f616fb04a387b9c3c6209310b08a20143eda1f5179fc85abc172215e30ea087f042f820bc16a0285c7c3baaca050ef78bb6c194a1fbb06638761c2a4e0bbb0eb3b3543940bd6d90b2abbde42f6a1f9d0f0d8246c2abe1d8b0bc5b0aa43b3608bb0bb585c6c10b615bb041e830b54e823b86ea02f5b656bf2bbf90ef78748d4aa27caf0eb387e741776155f04938593477e58805860085925adb2422f0fa8bcfe42d5e0b910fe0bafe43a6a1dd50bea85c7c2f92b5f90ef7856c577f21d2373d89f2bcede61f9d041eb0aa42abdbbf98416a38e458820926f5fcf67e59bf2171f5afc877bbe7f31d7d278a876ec3cf60bbb04bd8561c124e17674dcca95453bf30c8304bc8548c3f99cdf98b2a85ed503b283c8dafcc3004930e9cc105c8a38e42f820bc152a8a51a41949d9f986008569543f21def24c38bb6c17221fbb0be087a1c3b0e2326d0fcfbde572721f9d0e91927942abeb1790fad8336c9e2a1d8b042585abc15560b6b0f0d82c6c3f3609bb055d859542bc6abd8cd7cf5b642bd21f35055a87ad45fe217e905959a32c3b160bdb6b6c927951d5288710aaf85b14bd9e164d0b5e831ec2df608a70ad3878c4145a179104b68304c586a89d8dc7cf5b642fca0b750bba87c54162a8871066f877bc2e3e0a8b0eeaa7de4156a17e93465927951d528f78cfbcf3de5def3d6d96b5cac5439ef31f9d47bcfc1c42abe0c7b0f339f4132ef31e490ed98777417ba1f194f3cb15e414f9db798fba9fb3d52f1eb798f6f82bfdb051cb79c1bc8297c147e9ad150ec8a584140e0bbb0493b1b4306f3c97956bc7f5e63c0e0c7b6ebcc21ec16cea5515d306b5e63c921db36c148777417baf9792f17a49c53cf2c5798b33a15e6847aa550fcbcc7d143eddb9798f24876cc3bba0bdd65546a5e629ea7d2ee4bcc25bc3e8a1f196f3c6c5e63afa1dbb0f3d82eec12f609270bb39673bfcf3d6d95f3cf6925ad71de79f094bc1c33cf316c565548599c3cce0bbb063d876ed9971d6798b24b5b654f721ea324f282c8c2e660b330fad8236c19b60adb0ec585e2c10960c4b0b158786c1376086b0ff587cac157615eb17f8aa1e5c8f208f10bb88e11c2f92e1310e9a87954578de4798400ba1e43a6a1d650bb292d2c2a721d2106447a1e7adb2e130d43cc77542c92d6d924f282ccc3eb608db066d82b6c3b16178b04258312c3c361feb0f9582aec2bd6d7b90f62a5ee46921d7b9eb6c8d19b2f73177127bf85f234f7308010b24b5b6493ca1f5b046d8336c15b616db0ec585e2c10960c4b0b25858ac15561e1b0a9d826ec3fd61f2b055d857ac14962ff174dc823c42ee215810be4b16e42f6a0b55695c716e7adb21d350b329222412e609f306597a6e6100216496b6c826242d1217410ac0874856d721d3505ea85f242b621ec526ae854cdc261eeb98ebe876cc16c61f63229782bbb6d7337076b5cf5b6493ca1f5b066d8762c10961e1b055d8d19bb57349e5046d82b6c2f160c4b0ff5857ac3d8a92b8e95cf5b6412e592b98e7882f4c6921a2b9ef188e11cf7c982b98f8cb71c3f9736ef72967831ec3a4e0b6752a8bab4399730c01525c875f3e9730c010ebe8e30418f6087b525cc2e1c3a4e0b6759a87e2e618f6087b05c38749dc9e1e8b98600875f43ffe094104cc85664172e0ab7046787f3c185e092f0b9787e041206a7390e91a5b643d9e155d771c875d416ea38c114c8859e34e73de39609ca5b643d9ee1390584858b43e3216c51c60bb8e5b7620c7b0bba82c543f3a1dfb053385f9cffca15cf5e0c878c43b66b6c1066885af42c9a16670b0485674177616330f9387a9c2a166bdcdc9cf5b65cf620bdb0bed820ec3b16178b0625856ec3a3654df1644784e63c1e0c95771c704e613160a950f8c85b157871de39cb6c855743d9dee398f8c89e435c730c7b2a4f8e3431c7309310f189d014f33e8970cb1cf5b6548d1e6398498878c5b4720a490624b0dc46b6dda3985fd8201c1776167b0edd8759c164ea55144b8748e7adb22ff152ec788e63ffe96d904df708e7adb209550aa999f1378730c010ebebb76577b21df505fa87fd42eae09770e9faa0e5b762e7d94c1c94b3c18f61fa70533bcb6330731ddf2817a20c350731d234418831ec3a4e1fa705338205c179a15b30eef8c7ec3eb60cdb0b6d8762c1096164b0b1587cac1496) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f15488a8327d722a0c7b043d82e1c16ce8fb0dc8af5b64122e220166b4af1a42b5dc915d2eca245618ba0abef88ac297c3cbe155d4f12644563ffed6d9690abc85531cae2150fad8336c15b61d8b04258312c3bd61e1b04dd87cac157615eb17f8855742c3efe7904cfa60a418f616fb169d823bd142bc23904b97c8563ffe55e50b1f74856178ab2856e0a7885693ca98e4d10ac20043dea15f505efbe0a43e3ddc158fffab055c8d2163ed60ae63943a4649e50fad8336c3b16084b05b582aed502a155d0fff8267d6cca08ef6d5cbc9c3502b9829063d85bedc8d21fff700aac494175de015daf2b8893402b1fff0aae877fb002b1db30fff857a55fca1f735492877fb5fcb1fff53f28575c39ee1d5f041f875fdcfcb155d7e4269f963ffe9c250eceb6f942aba1f5eedf2c7ffd57ca1f190f7b6af963ffef3e50aae85d7be7cb1fff0aae85f5c2c7e158f0545bd794133e8de50b0fa6395ad721dd556f2f0985faf208eec6f2eca1584c1f5e5e034a60a36bcb1d7d0edd879ec1776097b0ac385d9c2af209790bac9edfb33cb0b090fffa479416ae1e770fcf858fc2a7ee2e4c8f2c76cc3ffeeee55572853cc39e609ff0b8c82374eabdeee58ed987ffc2ee60937040785b7dc5ca1dfecb72c76cc3ffeaae50a79873cc13fe08dd7d54afaa507e21ffad572ecb9595cb15d70e7b8757d09c9b2e58baea7093a5cb1cfb42bc9ac53c5cbdce5046ebd39559ca9c25041fa5393b9cb098f0647a29c53849ace58f24874a5924a1e96fa72c235c3aee0cbf7272653962dfe84e4f272eac1411ba0c8ee272c5d742b1d84e58fff85bdd124a1d7eec72c7675384998e58a8aa4393d1cb1fff04df8777c3b7e1ebf0bbb85efdcd4990e5eb6c82a2d2db291d11cb3bdd953eca17bf575267d963afacf650b81aa4939ecbe92547b2c5575f109f7658fffb5b643bfe1f5f0f1fb88e59db216c548b2b04954cca1f5b066d8762c10960bab05b58786c17b6153b0f9582aec2d660ab317f8bc9c43ffed6d905e998dcc133e5bc90b0f825cd3052b2850af987bcc12a60c7b0bda85a4c2df60c4704a38b4ede0d21f790477aa6942e0aacd8c8b2f5b643da216c56092a9995acca0bdb0fed8762c10960b3b0b5982accec2af270db32f84a5baf1d665eb6cbc9c51d52b264d332c7ffdadb20b7561308781d650a0c7b0b0f82d9cf95ea5517d30823bb64cb1fff6b6ca0194117616bb0ec58312c3f361d5b051d854ec2f3638170b5982acccbca099f38448587cb792982905a9aca1418f61e830ec185bec2d262d3b7834824c411de16110f09830b44e360cad0b94828f300cb08010fffb5b65fd4a153b0e9d8762c2f160b2b0bf585dada472dba5058a8267c39e20bd374189adccc329dba58fffbf69418f60b8705b3a60a54aa2099f04bcbe98439e20bd304ecb51c411ddfda58fffb5b642df61e0706238251c5a7608ef0fbcac5442c3ef0690edd879ed534a0bbb04bd87d542ece0baf52a88d9eb534b1fff6b6c876ec3cf60bbb04bd8561c2ecea551144f8d9ec175dfea5eb6c9d1fb7d4b1637669277a97adb22788cf52f5b64178a68bed752ebb043b7e1e5f0f5f8335c3e32a6a56dd879a97f10aa6a58ecebea950d4b96d90b2f7ea970e4a09450aa287514168a17450ada876d42e6a16b57e52a0a958ca21e5f0adfaf293054bc6510eef7f2978ca20b76de52fd29413161f1963289b1fc16de7f570ad77d2961002d6d90f8cb19443d9e0cd705b7856bdd8b2a7b1062e9a795014ad1510f8a82c55a9521fef064fbb544c6e61cf10e90b4343014bd6d9772887fbcc6e6153b6ce0aa6443b16e225056887eac2fd60c7b2bbfa2b050d520c9ec392eb49416ee1ddf0f2f87b3c2b7e0cd76e9282c25c64a1f190a8aa9ec54701e325eb6c8206418ba69e5054585455e551dd25eb6c8b5ec1516ec58d692c7b458ca1cd25860087ffc18820a410aab87f5c2a6e1d375c92a14972db2155d056b6e4972db2f3c5056b664963bbee9258aaeaac13524b155d4e127249611ba9c24c492c263c11bafc84d892f5b65e0d22c411b3d78497c47208cd6092c7ffc13fe1dff0ebfb9f14137d9e258fff87d7c15be09df5b42638963c9296251a9387f244e359625860093c5439f60afb05dd87eec140e1ea70f23961bc2cea157517f3824142a821e91331788f23c44b0c010f2485bec3c0e4094fe12c3004e10ac3f17278670963afa1db30fffb9f143b260c530529823cc126e1d3704078283c3a5e16df0f9f82ffc3bfe97c50ba282a2dadb2b7c50af4853d416ea1f750b8c9f4bc3f1e0c7b043d82e1c3a4e0a676a7885455e5526a2f04bf6df179db28b710fc765f163e32ea48f3e2c7ffdb78a1e950aab829dd878a175eede2c7ffde78a1537060787b7d878a15fef9e2c7ffdfb8a0a3705fb8337c3dfec3c5ade7ad0a59d09fdc5854587ffc2d8aa6c50aa287515b38a1fd704fb87d7c175e08ef6742831ec2df61e076130b6704cc65d9c58600879242c5ac1c50ff0820442a520c570fcb828c508e21f19596270717dd8a1f194438856dc3d6e84712b3f7bb163c921db30bca87e5418aa167704b785abc3e327c86d362c30043c921fff6e6287f84102215290feba0b1416ea17750518acb1639f61efb05dd859ec2c2e09675b6060b16146216fb063db6613b98b1fff7342b69143dee09f7041787d7c2c7ece85063d85bec3c0ed1450fffa63142b1edbc9731c663162a2ac2614862a58e43a461fff5fa2bf514133d90c5eb6c8bfc43e56084b066d927952c71bf458fffac51418fe1f9d4b1cb5b64164608a324f287d6c11b60cdb056d85b6c3b16178b04258312c2c96162b058d87e6c2a760c9b0aad87cac15761e5b0525b48e413da9544fea2c75f51c72bbf90edd879ec161a0bbb04bd8561c124e17674efc6551610021cf105e985a242e3a0cb3058eb4ae42e820b21042682eb4121a1dad25c76c51762f2f068e8a2c7ffdadb217e505ba87c54162a0c950b0f8267c2b1ec64524f287d6c19b61d8b04258786c13761f2b055da4e138c8b) (ReplayFast.packedGroup 6 0xc010f24af9d42fca1d7505ba85dd410eae8b97dba879041252f1b4fdbac30043c92cb750520874a42c6ee3b4e5bac7ffc162ae375051f875fc11febbb4f1bac30043afa1fff56ba877d417ea0a5f0f1f82cfd3b69ad75f092b15d419be0adf04efae4d52db2154564bc8797b8aebf17505318767c1516c975057785515acf2bad4e4bac2c15dd7189758466b88e3e2eb96d94e12856fc2f7e81350aa28751416de45670ad76f9d618021d7d0fffb96d4128a15450ea2a99d42b320c2f049785cbddc71a6758ebe876cc3ffe97b50e818758c16c61f630a79873cc2c6e17f704ff82bbc3f5e715b0f8c831ec10f60b877de497054761e1cfb057d82eec3f760a070aa38791df0ea16750aba8211410f21604fc3aea1d4942a0a45056a89d046fa1a8758f2487ed42c6aeca177da82eec39f61647554285814165208790b0395e543f761d46f7dac7924140e1547059495e543d220879536c65ed63ffeebb505eb85bdd0f6b0a3f0ebfaeed62dfe97794b6c87afbd76b1fff45dab2ed63c7ee124c5dac3005fe6a0c0151da82905c76b1d375c9268ed618021d7d66dabf6d63bea0bf5052fa76d6197ea3050466aa7639b6b96d94e128797d6b6b17bf0f8ca56d74f62b9d8f2dafa2e5d36ad9b50531828dc17eef934ecdae80d43a46a9b4f4dac23fd3e69a9b58600ac6d43c82f1b58bfbafcd3636b1d7d0ed987ffd096a1d030e79858dc13fe0a8b4b6c8545493ca1dbf6b3c87d6c19b60adb0ecf8762c10960c4b05b5877ac3c361f2b055d857ad656aa0b50b62b8ad4679222c0d95ac59d411ea14f5765a78ad618028e390b7d831ec170e1d2704bcbf4246901ecb5eb6cbbae5f84a70857a8a876ec2af2091f05dd875646cf61faec25ac7ffd516a1fd70545a5b642a2a9194d45ac3004151696d90a8a87a8df92a0ad70520a7093416b0c010fbabe2e552f1ff358f20afcd72db29c250bbb67cd63ffe0bd70b7b875fc2dfef735c39a8575c39ee0bcf041f828fd2db2b994c39ac2005666a09810f9b8333c2a5e96d90b67b2495806a160ed99ae0cd417fa08bf619aa8cd72db20bbee19ac2335524983358400bd4d411020a810baba5b6419ae0a8b7acaab353ea6bb9350afe857dc3a7ef9350ec7a5b65924a15befc9ae5b658069b935c09a831dc18be0a5f501aa44d52db20a8b0f5185455892991358f87a5b643cbe08dd4f12604d75c6a08cd6aeca5b6415ea16a35a1a6b8d610021649511a87a043a620b3104bb8780416020b77501ab68d5924a0b36ed1ac54543b728a350ec587d6c93c98a358aa5858adb1ca5e0b0b44820643dc1a235fe1a82bd41516e394fe1ae30d42bbef8854538876e415161515564a630d71ecaf2154e126d0d62bbe09330545a00d5c7aa0c150b0a85f94111e1f1f05f785c65a06a08f511008245c18f6dd28e81af5b642d8a0aed7974680d7ffaadfd4e01ac2a2deb2980358545ae353ffab1e490e94afa93bfab0a8b0fffb1f542a6209770e7b87bdc3bee96d905bbb2494ba16bad4e3eac30043c921fff51ea8790412520c97065b827dc2fee96d90bbbb24942e6ee3d58a8aae35347ab1d7d0ed987ffdf3aa15030e81853cc2c5e09ff0f8ca5b643b7ebad50bf2854542c2a0b8f048f85b152dc9f9d5d4ea82f3c147e96d97acab365353ab1fff5d6ab0754199e082f4b6c85b3d924a15150b0770757adaaced50bababb5419aec9250a8a85a5b5dabd6d95da073b57edaa96d974727db56119af595717275b563ffe1dff0f1fb88e4119a86d5facaaab942b1dbad58fffb8b5599aa1f370667820bc2c5e96d90b67b2495eb2a160ef16ac20043ffe08810bab85f5c186e96d97acaa376559abc9250b4b73357e9aa09775c6a7d3563ffea4d56c6aae3542aba1ef6d26aee3543bee96d94e12b635371ab0933746a763561266d5d9746ac7ffdeeaa0af50abb8317c107e163f0a9f87cfc3e32af550466bbd543b3a085d740c8223bdeab0aed31796bd562bbe16c520e7a3a13eeab1d7d0ed987ffd2db2e3950edca9e543ac60b630bb187d8c29e61cf30bfb827fc3b7e935505c785b1533c993558f6887c642d8ad5550b3f87974890a164d0b5e825b595521ea7404082eec39f6bda8eaaaf5b643f3a8ea90aae858b4f8fe8e250fd78578de0aa15930b49a7a94123e1f155a2aa915411760abb0b5d8762c10960c4b05b587e6c3ab6153b066d85e6c156616b31c0b8a784185a09d30f2982e0c3b0670890ecfac95417761cfb049885844195a67b50efc6c95618021dbb050387b1c3d4e9ac17e12961bc18f616750abaa5da43eb208790aa0998bc17c9b455f75c82bbc2cea6d5f169d69157adb2c0550fad825cc3b161d5505b58786c2f6a68cb0b82be763e0abd6d905ed87f6c3b16084b059d906fb80abd6d90b49bfa942c2629e10e9d82cedbd4a39091ab885e2c10961d550add8546d3bb1a7958fffb6e542eee09bf0f5fb7653b72b1fff45ca827dc3afef5954eca62e563c92d3950494aa493a72bf59566caa7653c72b1fff0ebb878fc167e1ddf7acabd393bb2bf5956f74676563ffe9c257172b13939b2b16ff657287afbeb2b1fff058485455b32a15d705e7828fc3afe16ff5ccaf9f943d7dd9958fffa46543bfa08370e9f82ffc3dfe15bf0aaea6c13232b1fff7f4a8333c105e8195d49285b3bfd2b1fff6b6ca0a543bfe17d70faf878fc137e1db9514a927943eb60cdb0ec58212c3c3609bb0f9582aec5fe29c250ece85b15c52a1f15058a8587dfcf2099ef14ae00552229a295cc7287675824982958edcbf257592a09570bab824dd70520cd6d64ac75f43b66c4950b81823cc2f7eced90f8ca8055d491c4958f8cbc455324ad6d97c428767531cae2150e91b59e43eb60cdb056d8762c10960c4b0b1582dac3bd61e1b0a9d87cac157615eb17f8b5c542d8ab515738a75c56162a155d064f79c57adb29115064f87fbd64d2f51505b7be9842e720835063d825e4122e1587110082eec39ea17470f63829542b8a477f29729b96c13a61d710659858942d11f515eb6ca28536a2b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x61cf6b6c85a8dec1aa7b1772882fbc15da0c5d419482f7c2d361e9b0acd8762c2f160c4b0f75822ec2f560beb0b9d96f9412e5f60deb6c85dd4162a6bb90f2c82eac3b16095b062ea8853741b9a0d4b6c9372b341b0b5d4b6cbc835ee6ac0350fc77c836128a15450ea282d142b6a17350b5a85574151e15bf0bdf82dbc2b5eaea50f8c8748c93ca1f5b046d8336c2db61d8b0bc58212c2c96162b043587fac3e560a4b648aba764162a0c9f448a82f4d4571e00d8fff854fc13fe96d90aae876fb7feb1d7d0ed987ffd45eaa3f50e8182c0c29e61cf30b1b85fdc2a7e17ff04ffa97d4171e17194b6c876fc192a16c57d54a47942a8a1d45057787ebc88ce3b0ed1fac7ffd3bea0bd70b7b87f3c107e87b4cefaf37d4159e0b2f745c737d61802d5f50f20855dd7e69d5f58fffb17d42c7ecbb4d2fac2c25dee9c5f5860087c65e3ea0a410fab854dd13ea96d9649282b5b13ebdcf50f4b7c7d618021d7d0edc85b15fb6a08014fbaa9bd418be173f0f9f8540411fa15df7b9a875143b6a16b54ada83255a1ea088ed37ae1bd52db21e5ec37af8bd42fca1775043a83255a5eaf7350aa287515466afb75528c74bd63b26fb750fc778bd72db2b5b4d17ac565c2eae15d7061ba7dd51bb1dcf5840087ffddeea0af50fab855dc159e0c5f041f858fc2a7e1f3f0a80823f5ea6a09450ea282d143b6a16b50f8ca7dd42bbe95b5687af5b642d46085d6a54879642f56178b0f4d82bb506519f758466a7093deeb) (ReplayFast.packedGroup 3 0xa5f0f1f82cfc197ef73504a287c6553b208cd2f3275a363ffee00d6e468764c172617930fc987b7c3efa0afd0affbdcd4128a15450ea282d143b6a1735065a85ad42dde086f0f8cac1441965dc8d8fffa0c343dfe1dff0beb87d7c2c7e1fff0edca25d4137e848d0b62a6c33091b1fff6b6c85f94192a0b150f8a8563c133e161f0545b66542a8a15b50b9abc9c417a61cf147869279411b67fcf0bc5821ac3fd6a2b8c786c2005adb2de514d18a78c4c6e616890a9d876c43b1615810bf5b78c3361b1fff0545b8c342a8a1d455186823bc175ed2e5169d78c363ffe86d4d186c7ffc2a8aade4c186c2005741a0c5f049f87cfc2a0208fd7b9a825142a8a1d4505a2876d42d6a156f0f5787c65e42a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x899066782f3c105e162f4b6ca0653571b08010fffbf6343d0208b704bb873dc3dee1df74b6caa49416edfd8d8fffad6343e9e1f9f042f8757c2ebe08df619aa1a936b1b1fff5ffa876750b1a0acf6f1c830bb0b1b1fff4cc687d5d0a4a1fd6ccc6c7ffd631a157704fb855752db21776d8c6c7ffd031a083f0ebfa5b642aba1ebec0c6c7ffdad1a) (ReplayFast.packedGroup 0 0x8010fffaae341302))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 84, 99, 113, 121, 123, 126, 136, 145, 169, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 126 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h84, h99, h113, h121, h123, h126, h136, h145, h169, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b38 b42 b49 b56 b60 b61 b63 b68 b72 b84 b96 b103 b104 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x8783ffa0ffc07fd86ff020f4007817fb87f703f740fb837bb01fe0efe82f7701ee0eee81770677609dc1edd076e06fee0adc1cdd02fe0c6ec11b801ba1f5de0f5c075d0cfe04fec06b83aba0d5c055dc32b812ba015c0e5d81970697414bb80970717418b810bb002e00fe87bf07e7707ce03ce83bf06e760b9c039d0ecef8367016743338133b0f4e034e86a702a77014e037e812706276089c031d0d7ee191c091d008e050ec3838083a0afc001dc3fd81fda07ec03ed877b037b405fbc0dd835da0aec04ed83db073f419f80edb86db02db43ad81adb02b604b6805b70f360736819b029b61c6c0c6d02360436e006c1fad07d603d6c1b58335a04fdf806b03ab40d58355b05560656812b022b70d960596863f023f61d2c0d2d0296e092c012d0f160716c0c58345a0a2c022dc3858085a002c1fcd83f301f34379bc3b981b9a19cc01cd83b301b343598059b8733033340998319b007e0fbe803370fa607a686d302d36034c1d4d06a602a6e194c094d00a60f26c1498389a0c4df00260fc680e303636058c198d04c60f46e068c1a8d07be0146c3918091a188dc1118011a1f0c0f0d81c306c340ef8161b834306df402180c1b0d0605068083782df070341818081b040601be8003075f70ffa0dfa82fd077d60df405f50cfae09f41ef5077a037ac15e805ea0cf5835f015f431e811eb007a0fba83dd7f03ba0dba82dd00dd61d740d7502ba0cbae09741e75073a033ac34e814ea0275c38e818ea04741875821d07ed41f680f6b86ed02ed4076832fb0cda04da87ad781ad06ad41568056b0e5a065a812d062d7045a005a83cd01cd6097c1b35059ae03341d35069a029ac32680c6a1a340a35c0468386a0c340435820d000d43fabe0fd407d50dea05eac07a83baa0dd406d5c05a839aa0cd404d5863507d541eab81d502d5406a83aab06aa02aa8255005570f2a072a81950295602541c55062af022a042a801507e560f941b9506ca02cae19940195014a044ac3e281e2a0b15c06283a2a0d14191581850685410283fcb81f902f943bc81bcb0cf2077286b97e0ae402e506720fb2c16c81aca05641965c02f812ca01641e6583990199434cb8299009943cf838cb073e02328219001970fd207d281e906e9603a41da502d2f0cd2033e8269006961aa402a50e520652e04a418a504520052c34f8364a0b25c06483c4a0e2406258689029f404f838fb831f06f1408f830fb043e003e83717c0b883f7a0fbc02c5873101ef41988377b813102ef41e88168b01a20ca28251700a20f2283910191603bc0a4501220e22e0c44084507c20dc2c3b78070a0dbde1984098500c20f42c1d080d0a0a841c85c1908090a18840885802107c141e0b81c106c141608060b0e820682814161e041a0501020e02c1808080a0ff9fe07f81bf905fc01fcc3bf013f206f81af9c15f005f218f808f9803e07de406f3865e005e43cf01cf3033c053c809e031e7023c003c816f07ee60db801b90f5cf075c035c86ae02ae602b81cb9065c0cdee09bc01bd0f5e005cc3e701e720739c3670167203380ebd814e024e402703c73838e018e434701473011c021c820e7c007017b203d80dd981af06af433b013b3807602af40578397b056c066c86367006c03ac80d60756605581e59065e072ce0a5804bd0e2c0c5ec117808b20859e00581f9907cc005ec07303b320d980599c13301d320a980c99812602264013383c601c64363016330f9e079e81cf06cf7028c0c8c8246004661e180e19030cfc343004321c180419820607fa41fd00fd386fa037a433d035d305740174873a706740274863a02cf600e81f6907b405b4e0d68056904b400b4c3cd01cd20a69e02681c6906340234c10d000d21fa80fa9c0f5037520ba803a9876a036a41353806a07aa41d500d530d54015480cf012a70e9e0c54802a07ca60f281b290594f80ca074a41a50325304940094878a038a703140d14828a008a61c280c290014e0fc81bc906e402e4c1d900d921ac80ac9c0590399204c81f4981d202d240693c3a900a92194801498792034f40a78327b82120262403103d130744049e82227009e0184814206426090801090f04c1c100c120a0802098702010241013f800207fc41fe00fe30df80ef8837c067c703780d7880bc033c604f018f10478e00f00f7103b80db8c06e03ae201701e71c1ce00ce21a700a71809c071c43c7bc18e030e20fb007b180ec076c41b600b63866c026c43d60056307980198874c706980298864c024c61e300c3102180418e00301fd101e80ee8c1ba00ba219d1f04e800e887b403b4606d00ad101680e68e0cd004d10c680468c01a03ea20f51c0ea036a20b501d518654025443ca01ca38194069441c7814a301280e28831478114021443f200f2305c801c887640364702c80cc88264018f606901a910548e02901c9102480688c0a2032220911868f078441420042303f00df082f87e05e001e10f700770c0dc035c204e018e1c11c001c21f600f61828f00d841ac381580658412c002c30f30073081980698701300e3083180118607a01ba105d0f01d00ed081680668609a01aa101500e50e0ca004a10c500450c16403a420d21c324002421e200e218188068841440044387080208400403f83011e07e081f07c07803b820dc005c186700270403801d8380b007304098031830460006083d0703a005a0875003506054019410f200320e1a4002410e200620c088010821f81e07801b8105c001c0c0b00130201801e81c1d000d020a800281872001204310382200020438783e030780061e80c060d0005010c800480c020010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db050d8246c080e0cc707fd837541bba0f33070a47596123608ba8ab2c262408360d1b050d82c6c17360ddb05188264415911865820083d843d891fa5850d85e961db61fe88dd2c6be4090113a5824382a1c1d0e0a1b058d8226c178e0da7076383a9c3d0914a5877587382314b0e8f07c1828041fba0b19078c83a3c1c7209ed0892c3cec19760abb050d82c6c11360da70763871441d4e17448be2c37cc1fe60a730479833ac11961ce107ca47b161cc204808b62c100408e61a45049081202298b0473053983bca218b0929056447d1617ba17458aec83772368b0485074283b3a3a8b047306b9829cc16e60e0b078584c22348b094b06a5836141e8914458239835cc14e60b7305a583c2c1dd617f10e7087c12330b0485059744616360a04008f42c3f7413da0bdd06ee85764290b048304c183ef2210b0ae307de47c161f2a0465052946c1608e6111902404741615e60fab059e4641613560bab053982dcc1cd60eeb0fd486c42280b0dd502038241c1436089b09cc8296c14611df9823e857e615fa0b3c8cfcc4dc42af21ef9878182c0c16791af982288292225f30df30205829cc15e60ceb07b586c422ef30a0107ee82c641e320fd88abcc26ac17560fab053982dcc15e60df30785833cc31c1187987ee82e4c142609130ddcc334c1f7a0fa7058d8109a33730fa7066983b1c26d116b9894c822a235730a1b079d44ae617360f3b0518834e408220a990d6c45ce638d20cd28d9cc262431620b928e9cc2b242a730f510218464e608860938889cc5e04081a0b1b0543468e619a20430891cc101c120e0d07050d8226c15360edb052d8371c33011dd987ce8334a2bb30b9306c98264c1fa60d33066946b6636020a52896cc2a242d6217808a6cc3ffc1cd6096b0539825cc1f960a8b0225824ac1556090d07c682e342e220f35048e83a6436011859822c83ef220b30ceb06dc829cc1f151b998f8c8390227330a0104c48106c1db611998720832441591169986ea83f9419a51299854e8334a39330ced0fc8452661d120ce907b4829223e330989020d8346c14360b1b05cd874023233141902004446608020a4b04d582cf429c20b430a0cc592419f1181987218250c1b451fe9878e82b222fd31ab1023146fa61a721f7105c183ef22bd3089b04e3467a6193a1bb088f4c28041b4e0fa7050d82c6c17360d1b051883a441c811f69874183ef22ed30ddd022e82b2226d30a5d06ee475a613120b9305f283f943cd30ac90669869a61fb60a9b0533471a614360da68a34c36e41b461ac1022547ea617860a528bd4c3a2416160a4b04d58292429c209e50c8447aa614e60ceb0e9446aa61ef608fb050d8246c1db60da705038788429111b2986e18274a265304630e94c370c14a5152982008584409011129821885124088d162986e683b0c24530bf509588118a285309730495460a629c2102989888294a3f930a73073545f2614e60b0b0bf844f262fe20d088ee4c280438a20b1b068d839041d220a3105cd8296c1436089b06d38271c30a1174985a8839023693040104ba83284167a090904d5829cc1c1516498790823e234930b3d0a7083bf411f11449850d82e6a30930a0104c48722414360b9b0518810c41d2208d105a882b241c820ddb0944c2c6c1a351c898c44826222913140106ea462261db60a3b05648397411a209688984c5fc412111d098240825c4149119098754833e22213048105b88582611620a488d04c60241d95120986b982dcc1dd60a528c04c29cc20130ceb052947fc61b220ac88bf8c3a2411d20b690524477c608020a6105b08120223e30fdd088882c8c20e11af1820083e8412c204808a78c23cc179518f18720836841bf11f7187ee834e408060fd889b8c768422c218e106f98102c14e60af304d5833ac1ed615e08a38c2cf414e609aa8838c280c11651fb185c982a8c32211bb1852d873441136089d0cd8c271c17b911b1858d8376c159116b1858d8236a35630df50958c35ac16e60dca8a58c7304159118b1856483b6c1fb60a1b054d8331c14ce0ddd0c98c297419a5113184c482e4c1bb60e07076383e9c38a20ac906ee839a412ba0dd509e8c28cc19a51dd184c4828c417360a5b050d8226c1db609c70d284734613120b9305cd8296c1436089b076d8369c138e0ac90669825741bb91e51858d8116a2ca3095d06694694615920a6906ee471461d8e0fa70c28c500417b91051850d829ea3f230a0107ee82c641dce08d7078783e3c130a178107ec82c6c19751291820083a2409020a49045083da41da11711859a82e3236231ce1023144c4617560b7307754544614360cc68c88c2f4c1c451111852e82c8c1d99161182398504422c1121185858768428230a7307218250c31011fe1859e835d433820daa89f0c100408c216c08af0c5b84128614e10ee08294a2dc30ba307d18390c39c30ab3052945386128617208c70c10041d121fa102408294408c20ed10e10833a4149111618239835cc19e60a7305b982bcc1cd60eeb07d5852823f430e8906b08608438420a488ed0c2c2c1e16088b053982dcc15e60e6b05d5837ac29430a530559877041f461721869182cf236430e8907ff83fbc197e0a488c90c39741591112185ce837723c43098906f481064159112218be08364a38430f69072883b4230430ce90508827423f830ce307de45f061fba0d83054183ef23b830ab305618118a3383097305654470608e20e408f60c2cd417e916c186b0812023583097304b544b06167208f88e60c286c1db514c1859e812041f560af3067945d0614020fdd076c8100c1c820fc1069c445061d86098c8f20c28041a3608db0720837c409111441822d8376c1d8e19808fc0c2c6c2f03045b06ed83b1c1f4e14010cc0c28c408621e8184c48377417ba0a69059482b2229030a1b020d462061cd60ba28840c3e94084a0f948b80c3ec41c811b0185e1811941b711d0186ed810c4320308d10564444061592095107204580617da0bef075f82efc28030b9304d982ecc19a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7c8f95c7c2c1f461b2b8735829cc08e6152b8ef88103c19da1e2b8a2084b6416360bb1068d8236c329a18128815c100423960ef5059083ed40902090d0ce5c3504171911cb820083a2413ea0f410240824841c420d2104fe85e2c17c60ead0fe68582c133a0c8d078682924360209b904e983a641e720445057c82c540851178b8d4582be42d8a0f45079c8480c13720f8507468274a35170e89077282b9414920f390788826e23e170d23083e832ba36170e8907ff83f241239150b8a2085ac40911110b8f5483b2a3c170fc30f994582e08020fa30735829cc08e60d2b024083884169917f3883e849743f1913f385fa877e41be915f387ee82e4c11860cc307fc45bce1b420e408d79c2c7419a512f3858d832ec2ef114f387ee859cc172510f387ee82e4c1b260e9305fe8258c1a660f128cb9c28041a3608db092a459ce1cc609630749449ce2f820d388e39c7ccc19aa09550dd9827fc154a0bf68dd9c3294159e040f02178377c17fe0ced0a2082c6c1a3618b30ca68508a3167099105d884e8a3e670fdd05c9850cc3aa60e6304b183fdc17fe0fb306f6868ce28820e93058d82a9a2867098907ee83af4137a09ff05fb83ecc1bda1441058d8346c11b60489054484b5424460b9b052d8286c11360edb04e38585415911d5384c482e4c3a461713067b8377c1f6608ed0bc085bf425b20b1b05d88236c154e194d0244810c41b520ac9076d8286c198e0bdd06ee82c74165a0cd3069983a4a2e27101307d985004081e0da707d3833b414360b1b096c82e6c16b60d1b0c09c4b54091110138d718103c085e0ced0bc084b6416361223068d8236c3a861ec28d71c23b42f020b1b068d8236c1976196307bb84b6409120bb10ca684b5232c70a010fd1835942c860431051887b9414f20e41075083f623f4711a304c88488c27470a3107cd8246c1e3a153488d1c262411da194d091c8753408620dd5023482b241db616e5050d84fb43ad11d23850083f741e321c9905bb4788e1b520ac88b11c23d41e460ccc8911c26241452121c8a11c280408621ee50ba447f0e14020d03069c87e0c12720d99021883a841c811ec384c485e0425b21e95058d82b242aca08db076d8122414360b9b096a4750e131212d90244838a425aa164385c98296c39a2089b0519866c23087041b076d844023f070a0107ee82e6c08b60a1b058d8106c178e0cbb049c834e417320d9907de83b641c811083868d832ec12720d3907ac872d23a070ceb0775829cc16e60ecb06b9877c41be91203820083a241b720eb9057083ce23ffb1db506ea85014120e0d51044d8417233fb0cc70a4086cf23dfb091b070d45bf61b4e0a67050d82a6c17360cc707ed866023efb0da707d38299c14360b1b054d82e6c1a360fdb09ea459f608020e8907708278419f1147d850d83cec2ef1107d850083f7417260cd1021882e6c14b60a1b044d829ec130e044706d38259c120e09c70a00878f23e7b0b9106c882392367b0cc704e38286c11360edb052d84f523c7b0cd3091e824d439b9123d84c482e4c19a60a5d050a8228c39ba09dd0a6683754140a11f1086e85eb41a1a0ec507948612239bb0a5d045182b3231bb0f650d264437614020fdd078c822641c1e0cd10218846541ff1115d85cc83ef23cbb0bdd06ee86976163a1930892ec271c233a089b05a88417614b604308fcec32ec29da0b1b04688116c0861159d85ce839b41bb9119d86638271c1436089b052d810c4146208d109cc4427613120ced096c85e0417620b1b046d812241de2141d0564869a42801121d849484d541461141d84c482ec415920edb050d86ce427db0cc70fc6477b61fba0aa307de8110c178e0a1b071346bb614020e9106c886e6229db0989079d832ec14360b1b020d83b6c08b615548ab6c26241b4e0fa705338286c16360a9b05cd8346c1fb6106d821886554320117ad866882e4c3a5a043105ce82e6c14b60a1b044d8111c1b4e096704e383b3428020cd306ee836b4142a08b28e96c2e4c19a2043105cd8286c1e4e0da704b382c4c28020cd3050a85f523f9b0e8907ff83674155209a907ca4573614ca0999097a44736138e0ddc8f66c387414a516cd84d182e3415fa0df5045a4533617260da704b387ad23e9b0a5b0ca68226c1e3a19b08ea6c510425121fb48ca6c296c39a2089b058e866c2349b0a9d07194493617260e0707d385ad41ba9104d866987e36163a0bdc8bc6c5c541bb91b8d876d8376c17b60a1b058d8226c1e760bbb0213836ec1972107507ee4623619d61fc907d147c3612fa0fbc8b86c26241fba0b9305328266425ea0415050a8379415920edb06ed83f6c14360b1b054d83cec1ef60b7b02138299c3ee20b85066983ef413c60944897ac3f741baa1aa902038381c14360b1b06bd82f1c19760fd90fb8834e416b20fbd05c2825f412891c7587ee832ec084e1be8883ac266426291fb58500810c43dca13b586a8839023b6b041507a883754322a04308f5ac22cc19a516b585b28334a356b0fa7094c87142396b0d990720452d61312041b068d8286c163604070e28874d61e520dd48a9ac10ec11511935822586b0408c51e3587a8825a22c6b09b10720468d61b320fd8891ac262408b60ddb0e9c460d61baa0965066947f5608e20a888beac297411651bd58d04827d227ab0a0104c4810c414620d5107a8846622dab0489054484b5614020431051882a8413820e408faac2bcc1bd61d288daac2e4414611355852d857a417b9155585648655614020431051882d4419220e40892ac122438ab0a8905788470230ab0a01024482a2415e217008dcac294c26220b3c8ecac3d6412711595846c83ef2332b0e7506fa4465620a20b9a8f4ac262422620b1b046d812241f520ba906ee837542e2b0dc7054d8341a262b1f71069c8785412f1191584838226c14b51e15873e83ef22c2b0fa906ee468561fba040d07fe83832282b10810529460561312041b068d8286c16360b5b06638376c151210c505ee47b9615220a308b72c2e4c1db6) (ReplayFast.packedGroup 6 0x9890fc3879fc15920d6504c8837441aa21b7f058d8693c11da15168dbfc28041a360cbb0213839041b3212728f3fc3f741db60ddb050d82c6c1e760427083fc5f0424e6093905cc85652277f17c10eca476fe140209890daf828541baa0d65056483d441cba096906e88403c08f218f08b9fc10041d120fff0700824041a020ce10570827841bc20b8905b38339c17ce0417068b8225c1d2e0b970b2f83814120a0d0506f38279c12321cde896fc5f043f9d1cdf852b832943f0e1fb5021883d442ac91b5f84c482e4c19a6124d05b281054349e0ac88b2fc2464343e0cb3055983c54192a1ce1052b833ac15d60ca50539825cc1f160e2b072582614215e0e170fce8747c08620cd106f3859f41d4617110c144747e17361f87050d8279c178e1b3b055c4687e3bde1bef023686abc27de1d7b0476874ea2fdf1f870daa46fbe3ade13ef86528295a3bdf0f0505428379c13ce1caf0804829cc28ae0e6b04e18118a31df15170b7b8459c2edf155702448715415911d6f84c2875ec14ae09850aa7479be1fba1bb705c1833f41c191c6f87d983294130a1f2e8837c5f04379d1faf86f982fcc081612f9053982dcc15e609ab06e583dac3bb51aaf87b68385a255f0cf10484472be08ca1fd705e1864d2215f09ed0f97c4e94386e14408d97c37d417ea0d09048483b04194204808f17c118c1f4609c30a70448be13120ddd052e83974371e0ac88fe7c264c3b9e0d928de7c264c3d9e0d928ee7c3f7417260413070986b5a3d9f0fdd05c98338c1ec60fbd07f18334a319f0fdd021382a9c13260d93070987f023a9f1f8109f34553e2af613e68ca7c244c1789114f8e6b824e23c9f0af30b27c33cc3be11a4f850082644304e0dd106cc84ed2209f0f59046c87d5a2f1f0d71048446e3e356a0b9289c7c24141a0a0e0f050785de41aca09910e13832ea251f0aa3065d8249c3271188f84c48376c12f60ac9020a83d4408091d0f84538269c14360a9b020d83b6c15b61d868907c3f741976042708ae83f62201f1f870548837422fef0b7b067d82e1412891df78fc3837422bef124d020a82b2223ef10f7054447bde3eee0a888b7bc3b6c1bb60a1b058d83cec114e1b76887bc6d1c13111f7784c4865cc290d1b77821387e9a26ef11670244826241de211b10add479de3efa14008b3bc49dc1f660976893bc4cdc16360cbb021382a9c130a1fa704bb46ede14020fdd068d832ec150e042707de868541d060a0d07ba8240c1c820421071c47cde15921737857883902366f0f75072044cde13120b9306ed83b1c1f4e1c5106ee82c741e3a10368e1bc2c6c286f0427055385f5a206f1651056447f5e178609b88bebc3f742dae130706c9828341c1a0a0307be83ef22daf148507ee46b5e1f7a0b6306694735e14020fdd056c833643eaf184707de45d5e1fba0f99022c8605c1f79155784c483924334d115787ee839f416fa0d388d2bc66540901125786be8364a38af0cd106e84515e14a618290c464415e1b4e1907050d82fc416b604888ecbc32d41f79159785e38109c144e0a1b058d82a6c16b60ddb064d8761a312f0a010720867ec25cd171787ee8244c1326040305e24545e08360c9b050d82a6c1e7608a70fb34485e19a608e306a24505e3a0a0cf28c0bc28041e360abb072083b64127113e7865d8109c2acd15e786ea8679e080e0e07050d82c6c178e1d668973c106c19360a1b054d83cec3ecf0a270fd345d9e17260f33059983b323acf0cbb0ab3c2a9c3f4d196785508374222cf0b5b066d82b6c1436089b054d82f1c157609a70fd3c3f742f8218bb04c9824e41c060fbc8cd3c2ec415120b5b046d8286c1636045b0b134529e1f8604630c9383e323e4f1ddb023145c9e172609050682832bc224e042e8c93c50a412d51127850a826442d7116278518810c416a213988e13c2c6c304d142785468118a304f045b023d8381c1ba20e79077c837523b8f0b93076d83f6c14360a9b06638299c1bba0bdd052e84f42318f1a5d05ee4431e17061f688fa3c2c6c32e5174787d9839fa368f185506d882b223a8f09890c4387902328f16f3049c4451e29e60bfe8f23c334c28fa0da68d23c3bc41be21b068e23c299413320e448c23c29641c8110478be0824e23f0f0b9b0fc18286c178e17c08ec3c2a24210e04888cc3c280413120ac90504826c41ab61efd07204521e17620ac88c43c3bc42bf5108785008262417e213fa8d83c57ec1c8113078553845ec090609928c83c280413120da707d38299c14360b1b054d82d6c1a360fdb05448122427f70e4104f8857ee13620ac88cfdc2804114e0ea704d38286c11360a9b020d82f1c15760adb0720849cc1f820a888ebdc55b42801157b858d8510232f70b1b0898445ee1fba0427055383ef41326097d0749451ee14360bc68c3dc2cf413560bab053982dcc1cd60eeb0994456ee1fba0cbb021382a9c317617c107de8244c132514bb86f1826b231770fdd093985f0411fa0d928d9dc2a6424e5133b85ce84b6a3a770a9f052b8377c2475113b8231825ac12e6092b05c6448ee1dfe1cda8e1dc497417b9143b867583bac14e60b730765839ac17561ddb89f983e8a2bb7047306b9829cc16e60e6b0a528118a25b7125d06ee4736e3236139b0a2d8556c39c204630bf4839ac253614708aadc33ac1dd60a7305b983b2c17560df5094d82cf228b71b9b0e70833ac14e60ecb0f6046e6e166a122889cdc666c1b860ec30dca4666e2d360afd0885837d22d371c9b06fa84a6e159e131a8e4dc3b2c1b960a7305b9833ac1ad61ce107d144c6e14ea1d1b845f8546e24ba159c8c8dc2b3c13fe0bff0c0d873841dd60b7306b9854aa3037116b0bf586cac08c517eb8875810f42dd60fa30735829cc08e61df10f0545bae15fa182906578294c2fe61d030cb5443ae1d860fc3059e83eac15e60cf30ef8871ca32d70ced0207445ae15a61f2b06e18100408c60e6b04b5835ac14e6097305b9811cc1356092b02358372c167a0b3504fa82c8409020d4105a0811341da6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b04758322c1516044b049582aac1fd608cb190c810b46a320b35100c85384167a091508158515a6a33040104fa88fa41642090d06a68c8c41a820b41022686c0436161468990cc10041a2a0895100c827d41642323106a082d041b712019820082cd41e6a11850a708c8c412b20e21057c48fa6080209f510b4844ea6bd30a0104c483f741232366902208290412620d3107a483edc1cee23690ef88ea04120a0d05076b8335c1aee0cd10652810c41736045b050d82c6c178e0cbb083f48da612ae08a5058482d6c14360da70a008c6041aed216986a08f9a6164232309734c329476113669979483354114a0ca506928395c1bbe0e7f1a54839b4081e0b6f045f877c416c20cf10239839cc1ae60f7306798ea0414e6097305b9823cc15e60d0504f983b2c1c560cab021583cac1f563f31021682cd41dea14bb059e4d2a617260bff0567827fc2ada20a9892e8631c25b52f2987ee82e4c5c520e6304b18354c08ae0bff07d9823b43465252985cd8116c14360b1b076d8236c3ded2e2985008262457920b8107c082f841fc20cc906cb837441736045b050d82c6c178e0da705538500469020e569de4ce44417252bc984c482e4c7c920fed020e828741f1e0a5f06df825242e8e32c89f64c286c1636089b020d8236c14b616d49964c28041fba09dd066382b1c1d8e09c7050d8246c1636089b020d82f1c13360d47065d8296c28460a3107c88370413820bc10fb8834e43e1a0cac9f24c28041fba0b9311788e624146a0e35049a83d7c19ee1df11d40824141c5e0cd106ef810c441620fb3047683e6c14ba16fd0ca68246c19a6122306a38b4827313098907ee8fc24137a0bf70ef8849747502090507978334413fe043107d9823b4173612db05ee8286c1cba17a49f84c87c456120b7702078ec2611da1d4e9584c77c416c204730739835cc1ee60cf31d40829cc12e60b73047982bcc120a0d0504f983b2c1c560cab021583cac1f56042d1804823b45f4130099bd8832bc085e125d083e8567416ca0b1d045f87ff413ba3f3106f283a741dea0b6f067883ab243e30fb30a008dec42ad936f187ac83544241e093906fe8281245e30e090676850cc1402098907ee8f1c41f6614011bd88cf441b4e0ba707d38299c1ef20a1b048d82c6c15360b5b069d83f6c1512048905d887ddc15920981079e832f41de209d909474f1c625b212230ca6810c411a2141c9438c39ac121a0a7307e54fec61b320a9105bc4dec61402098907ee82c641e32089907c78353c119e08bd055e84a3c16360ddb04bd83e9c28021d3b048284e3c1c1e0ac9020a83d441bf134b187d9837b42dee15171f508d1024163112904664fcc613ea0bb5053a8243452820b3c9598c2804209e0fdc9198c2624172609a506d283c3c15de091f044f82464130a0a9f07d9832941baa08ed0cf34c8c6080208e10a628120258630aa308ab8288a48633a210702824141a0a0995054a8246441a20fb3054f8f34257a31c6905cd4cf461312140106d383e9c14ce0a1b058d82a6c17360b5b079d83f6c1512177905d887ddc1592153907174f3461aee09ff05ff8395c1cfe0ddf0567875ea41a326510452832941a4a0d77054f88d441dee3d5091a8c39fc5aa13d5182078b5461cae0ddf056782dbc42a20cf10e8d4854612121d450685853c4760126518500826241fba291104ff82ffc1cae0e7f054f8377c159e0caf0217835dc19a217f314488508c2ada107d05cd83e6c16ca0a1b048d876d43ffa0edb04c38111c178e043b073382b241a1a17270538834b41c8218dd0b118108c1f79289184c48106c1c360d1b050d8246c16360b9b05238376c1b0e0fd106868264439ba15f69c88c73742099291184768280413120b9315708110414820d4905a483d241f6e0e77076b833444fc20b1b06c38391c1f4e1c5106868737435e527e187ee8109c154e17c11a408264c1b260ba702338338c1236089b07de8291c170e0a0307918343419992ae18500826247d423d6105c083e0417c20fe104648365c08ae0fd105cd8116c14360b1b05e38369c154e34809eb0c2e4c52c20b5312b0c53cc72c3157b05534a5864cc20aef07af838bc19a21f4d02184998613120fdd05c98be84137a08d3079783f3c25b6125d0ea682f741cba1fa505cd4be8677420f0f0cf38e682774333a10aa74ae861d8e122e99d0c28041fba0b190bbc84e3c32f60cba9cd0c2624172609a506d2837527d43098905c983fb4083a0f8f052f836fc08fe0edd076382c6c27cd24a189da837427143047b0c478359413220d789f90c242456420d089b90c37444e431e5109f34ec863c56040e9590c10041d120cb10558874225a430b1d07b182ab24a4304270be08633a5243116707844c48608260f9d05d64f88608020e890478844224c43160902404e88608023a811de08738419d60eeb053982dcc1d960bab05fa837d4166a2fc1879a8df06167a097502404ef060802248105fa837d4166a0f350240825d430f539c184c482e4c134a0da504f782a7c1baa0b9d06b685e325583040105828ea0427c23f4112408de0417ea0df5079a88306114204809fa0c2e5439c20ceb06f5829cc15e60df307658222c13a20df505888244425212941874483b0c2282171105e4822426c83040107ff83cd4118208b105c6836341b86091c9a20c2804131231810bb74a1063be2328106e1850ec14a52f819d4084f826f0329810a4c82c2c1e160a7305b983b2c1cd60bab0f9349606114e0a27096f4a6063f5e0ed098c0c37b422cd2181820082fd41bea0b35079a89402750315db06e184822650304630aed839ac2f923b009a40c23b420dd248187658372c14e60b730675835ac26512f018200877c434ad27018e948268a760304010ef882fd41bea0b35079a86d2409012501823a8a40272031fd50c4b4a4061f6a14c09880c67fc3f0e1e7f07a8810541ba22c01058d832ec4403042709df86dfa58030e3b04bd8381c1f4e1dbf06ea8106c19360a790dffc286c15360f3b0513849ca33ff) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a0d848b837346471320d86f68a482441b0fdd07de82f1c1f8e0a1b048d83dec1df627f506e28375412ca187893fac2e4c08aa0fe5090b4cfd617260ad9048982a0c178a0afb050d83cec114e043905498238c148a1698937ac3f7419f609fb02138f4d466693cf585008262417020f8105f083f841cae297507e84fdd614020aa102184ddd611da0ace93bac2f14138a089306498115408723e5904a24d5d611da0e5692bac261476113975855283c2252eb0b9b022d8296c14360b1b044d82f1c1b4e0aa704e385f043e893c7584c48369c14ce11e9050d82a6c17360fdb126a4fed61b4209d897dac26145ba937b586b2839e24f6b0a310cf48db52576b0cc704e38286c11360a5b145a4d6d67342040707038fb24120d31b584c4870ec46aa12db064e82e6c1cba14b0955ac8ad411da0cce915acb2d411da0efe965ac92d411da0dfe925ac23b44e6a0d3e945ac10c414620e9106c88280430860988939ac29fc13be3e54959ac3294208d333587de82b64329d3d35822c82b8c16893535848d8329a4a6b098506528553a526b0df90828898d2426b0ed50a008af441fa1363585d0828324c6b098905cd8101c198e0fd106ea82f741bba0b290ee386482506b0bc707de4c0d619a2043105cd8296c1436089b04c38111c1b4e09c706868ef225bab0ca50af34d756194a18a492eac26ac17560a7305b98382c1e1613c8976ac373459c936d584c482f743b920cc704e38286c11360edb052d8935608620a3104a887fc261ab0d1b065d8109c24e617c11598824e276ab040104dc833041d7123558518810c416a21aec9aaac35b4224125558c1382c6c1976042715d2485567c4209089f2ac2c345cab0dcd1d1c8b3624cab1cc1192a4e9562dfa20a905c94c95613121c3b096d8b1561e3a19209a2ac262417260ddb0763878841fda041d066e4be561e9a0f9105e081032772b2529096a4ae56086209a1072048e5613120ddd07d4860526b2b0edb198a8376a732b0b93078783e3c119e1e469f4ac2c6c150e0f8307fa49a5613a20ed1020083a241a220e110dd24b25613560bab07d5829cc16e60af3070583c2c19e63f209b8ac3b5428020da707d38cc5614360b1b02438e0525a2b0fdd05c98338c1ec61bb8948ac2a1c286d311585c9836cc1d660cd2970ac2c6c1f4e1401099b4e8561e4a11f6950ac6cdc1f793215848984212442b0985160a4f05630120e2a960acec2413bd3415858d89056150e38158f37871d2502b0b1b0c674c05633720b92900ac6e3c22613fe5820083a241da209d1048882c44374933e586ed8ae8247cb0ca510f28cb9455ca0bed058b822dc171e3bd890f2c3a241ffe0449048783dbc59b20fee9572c8b9465cb0fff047f48b96199e09df112c4b39608020fff163282f541faa0435050b828dc191e0f6f067782e7c1f3e0e5f06af8337c17ea0ecb0539833ac39c23c6510b2c3814120a0d0505178273c123222651932c329413bd2265992c8277a78cb1d290bf44b1961ffe32a51232c346415ce0f5706878223c1b1e044f072782d3c130a29a495d2c3f7413321f71069c83f641f7a0b5904be85fda534b09191f5283294199d3ea595528333a5d4b0a0107ee8fec46de20e409552c3ecc761132a587ff8c8e41afe0f7f064b82adc1d6e0a4f07f78107c12be0cbf055f890941d860b3505fa83b2c13960a7304b983f2c19d6092b0e70885641c0a09050682823fc1a5e0dcf1edc832947bb2171106688ade2484b098907ff8ace44c0a08ff1262832941fd209e9050c82b2413ee0edb06ed82f6c14360b1b044d83cec1a3604270be0849cc127217571598836bc1a5e0e2504828ea04490228409262c3ffc194a2a0515fc8b61413ee23451b5c8920414e60bf507358509a468b098907ff824141a0a0995054a834bc1b9e1e7f122283b2c14e60b0b0675833443bee09910564832a43d9a1b209222c262417262ab905398334472f20eed0efb83acc1b660991066982b243e8e0fa696c2c1004610a0bf506fa8860455720f35074682a3452b20a7307058332c1c560e6b0b668118c3fc20995054a8328412113085874483b2c13960bcb1240829cc12e608f304ca82a5408e60b0b0505824ac15560d0b0484834246c822b2106e483ac24c0b0ab306ca8c762540b2c050765829cc1f963dd89602c2fd41bea2181155c82234121a0a730215839ac16e609a305d5857e257f30fff10dc824141a0a099506ca82a541a5e0dcf1edc823fc17260ca5127c83acc1b660cd306d383e9c14360b1b079d8880249f339790539833ac557209cb04b9824ac19a22b790e9483e3256f304110efb4cde608020f35024083bb4144211671c804e5e61402098907ff83b2c1cd60bf506fa886041e6a0cd11fdc827dc1dda15570f3f8459c2a2e100f056485cdc09113fb99d8086d2452b20d730ff082dcc15fa0eeb13804f6e613120fff046a83fa413d20ac90f3f823fa43733a811b5c829cc797136b986758738449022ab985fa837d41e6a25d89e5cc10041d960e6b05fa837d41e6a048104ba82cf417560b7307758738426512b3987ff838141d0a048506e7834bc1f8619050a708726c17460bf506fa839ac1e6a27d89d1cc3a241f12173e991ccb36417da0b17045b82e3c17de045f075f82efc6fb1203986528261412323b089becc246477b127d985398976277b309850ab6858045cd20a7e9eecc253412192dd9864a8416439c125d98200811cc135637c098ecc100414a63a81067583bac14e60b73076582eac17ea2fc106fa4b36644b20ea507f383f5c161e08ef06f78287c163e25589bacc3b6c1bb60fdb050d82c6c153608a702138299c69012559848c826145cb12959853a8505c5e012159859a858a27cb31d65047d4b966193e0fb3173449966114a0ced19e8878aa64b30fb318804896657320e3107b382d5c17ae0437079b836dc08ee091904bb83ecc194a08ed093b4ae66558224311198826146bd12d9992408118c1cd6096b05b5829cc12e608f304c58292c1a960fcb0595822ac1d56) (ReplayFast.packedGroup 6 0x215385688e04c4ca63a529b29c3344526926539aea82b3a74a70a0107ee8844c146a0e351629c267c130a11389229c2294194a040e9429c5e042dfa0b1b068d82a1c75260a0104c482e4c387612db072e8297419a60a9d056483b6c14360e9b05cd828c40862142317ca4ea4e140227b515098db5245270e0d05068e24c08420cfd150a4e24e14023f13051c82e841c813f1387ee88c4c1c1a0a0d051c83ad46627090307de48c4e218e0fdc9e89c2f745a270ddd058e877624a27170d053282664132225549089c261474a93e13868d82c6c402a1131050a852d254270c9d052683a4437622b9502064d04e130a34150bc04e04e1ffe0af518f18298c1f2e0a7707a783c7c15be0fbf057f82dfc123209850ebd837fc194a2ab50ea74c78e1ffe214305218390c12860d4305a183e4c08a60a9704cb826dc176e094f070f82d7c137e0cff051e838f412fe09191c3183814120a099506ca82a541b9a296311318c58a52c7265906fb4c58e080209a30735835ac14e60b7302398242c1b961b2e9131c77c408e60a7307358373413453863909186614165e23a31fa1837dc3be204730539839ac1b9a0ba291d1cfc8c1f8a0e95044a8606412d6097305458112c61460df70492828941c4a0eff04b782ebc1f660de51c5185734179d38a3875c8ed541d3130a38f3b8e88c4e853f23877f810044c460df706e682e8c1cd60d6b053982dcc08e60b0b04858372c2fe21b2e9091ca88c19660eff1b11c32944ae9262385528e88e130a34b09511c60641cd6096b06b5829cc12e60b73023982c2c1d160a4b0225824ac121623c30ef8837dc130a3f4291e1c3a2471860bcf074283bfc59860df70bf88cb0c12120d090bd48372413920dcd07c64cb0e1a2a092505128d30a59870aa51a584d30e11f2191906ac4e30e130a39431da1837dc7e8708a51a58875ec4e870dcd091d4ed0e1d1217f10484834242f520dc904e483734294d3943868a8225476aa118490a1c3ffc7e1a0d7f07bf8225c192e0ab7075b8293c1fde041f04af832fc157e272d04c283ffc11fe365d065283ffc1bb23a0306b4827541432352d04fb83b6c1bb60bdb0b7b8286c1636089b079d8109c721a30d5093985f04208e0e6f069785d5c49ba0ae50512836bc1b9e0ba51d81851143be13b0387ff8a40c1f2a1ce10675829cc12da0e0b095782cfa52070b4b07a5829cc16e6047305858242c7e413a0385008262415463d7d1e3a85fbc622a235505cd83e6c08b638ad050d8246c1636041b049d82fec088e0bc7059383e1c1a4e0cbb05538e43461aa13e70be08411c24e624fd05a883b64174217670651838541cd20ecc927ec28041fba0b9307208276435da0421052c8380c152622ad0fd883f4c1c993d7d87ff8bb541b9a3a810ef8827dc129a38dd19bc8ef7419ca24bd06e78caf41a5e387d12408eaf41b860ec30a2b4e1f608020ab30e708f05419d60aeb0775827ac14e6097305b9823cc1d960e4b05d582e2c145609f5059c8243416421a49191883b0c33953abd91f48a1c408c532bd986a83344142a3a4d058d8ae32497b040104c482e4c1ffe0fc31bee834bc61aa0cd1050a810541636045b06ed8361c1c8e08c707d38374415920d0d0669810441d921557056982db411ba1bd506da82c84139a3231049182d0417462dd90a6c82e9428d137dd8200848447b393bdd820083ffc1baa040707038286c16360bc7065d8c354566a1273069782a64242224dd06e783f0c7cba2dd90559835047cd21bd4926eca5741fb938dd87ee83ffc1966311506d383e9c14360b1b079d8109c61aa2b350939834bc24223e5d06e78a57636fe0b99076c83ef27cbb0fc30c828b6626cbb0fff04aa8355416aa045519f68bb541b9a3a810ef88619413ee3379020083ffc129a391d069784844793a0dcf07e18f676320a2d99055987384782a0ceb04f5829cc11e60ecb0515827d4121a0b2105c6835042a513c9d86b28e27416360eed09f34e2761402098906ed838ec249a0ac907ae8234412d21df7080782bc414f20e41020d86ffc1935391d84c48c35419a20b1b06cd8116c13760dd106948b07408f2124d04518623a583b040107c8822e41282188f19188248c16421c9b04fa4dfb6163627ed868d832ec084e258c99f6ce9b446aa0b9b07cd8116c1436091b058d8106c1db6093b022382f1c164e0f2706fd83e1c197613e706498280413120fdd05c982a8c2fde390d09398acd44b1a0e0307de8276422ae0459067e82d441742266d072983d9419460f13056482d741d99266d94d68262274db326d139088d5264db17ef11aa83f7417260b9b07cd8116c1436091b058d82f1c1bf60f870693832ec154e17c1093982a4c148a08fd021987cf4455929ad847287cf41e520e4c9f56c369c14ce0a1b054d8101c1fb6352d06ea48ab615460e230496838b41c9924ad85ae825a2715b0b9b052d8286c11360da704838dcb6622a0dd49396c3ffc1c0a09050682834bc1b9e36cd14964d4b613120fe904f482b22525b098907ee8b73414aa0d5507f4827a415920edb04ed8376c3cfe0a1b048d82c6c1e760bbb073d8346c084e2ea512c6839f43bda040306fe87dc41f720bf896e6ceb3417220cd107ff877dc11fd31cd85008354413f21a3507204db361ffe0ca5047f4eb361b9a0cd111f283ffc7e9a0e5505aa8da341a360b1b07d38c45411fd3f4d850082624749a32e50807877dc3f0e1e7f0720826441eb20ac9020a8b93416360cbb02138acd25c9b097b07d38ee3436bd3a4d84c48106c1c360d1b050d8246c16360b9b0203839ec1bb60dd104c882b24082a3d8d09264ee3611460a0495c6c116c1bb60fa70daf4f6361baa08a3023c810124b1b09391598834e2531b0989068d8559416360e49091a4da3617261fb505cd83e6c08b60a1b048d82c6c14f60fbb0693832ec5d4a0dd316184fc36161a3a0d172a4dc363cba0b929386c26241b4e0a67050d82a6c198e0fdb06ee8b15417b9390d868d832ec084e10470e6b849ca5c1b0989022d8376c20d9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7305798382c1e160cf30bf8877c4246a0e6506d78b21e1c4a3f209a43c26241ffe1517150382b241ea20dd116838340c70262edb053683414167e329b06e74b41e172623d306c98264c08660cd305098104c12660d330c478f76c11712a0784c4834a438ad220784c483ffc1baa0de5020a839bc15920a25076489fec08da151709ea49fee70261ef904d582eac1f560a7305b982bcc1c160f0b067986c842fe21df10bc74bbee13120b9311bd837541bca0a15020a8334c15920ad3107d811b4702610290f7c483ee1402098908b38dd2c151204890cc3828a432cd237b8500826241dda11670544812241c520ac907a882bc41ba2367b84e08625a4cf70e5d0f1a4e9ee11da33e4953dc3ffc48c9327b87d9880e244f70a0109bb837c42c69347b85828e2aa48f7098905c982c741e3a1e68903dcbeec3a993fbb87e88beee17260b9b052d8286c11360da704e38f44a7b770ccf04ef837fc1dfe0d3f048c8a0ec5d763fdb1f864baee1a061ef904d582eac14e60b7307c583bac527638bb151d810ba71770a6504cc8e8ec1baa0be504c4834e4371a0f3b045d82b241436091b04c883aec1f760cb91bda4a4ee080e0e07050d82c6c08360bc7065d8bbca74770de5097a4a8ee1fba1f9d095c834e412720a1b022c82b645069283b884e8103a60773b2102368fc327fb7151b1df94bf6e114e0ea7050d8226c178e0abb11edc5d5c24e53ddb82028281412d20bb907ac834e408120f3b050d8256a5db70fff057a8a56c172a1ce1067583bac14e60b7306b9877c446b60fcd1a998d32c74560a6d16658373c167e0b1b06b38a06a46b7365d02368c06a5ab70ddb070383e9c4f96372c94adc2b447026046d142d4f96e1b4e0fa702338299c14360b1b044d82a6c16b60f3b068d8109c1fb6251a942dc373476660ca51f0d83b5413aa311506d383e9c08ce0a67050d82c6c11360a9b05ad83cec1a36042707ed8946c3dee0fff04fb85fc45135329b85008262415220991072082b241fe224ac944dc3ffc208e17c109398b32c721a24dd0bab834bc1cde0dcf06d782b94174a26ca928dc3ffc4ad609f70512838944f553e1b87ff8b06c6fd60b3f0536827dc1402098904c2863ba5837381b1a968deac1bb5381b84c28c06a503735eb09264c06e2dee13e70a8b8794475d537eb87ff83f7c167e0dcd10658286470260a6d04fb4d7ae0826356a92f5ce3ac63d6232b19f94c7ae6d9a236b04c28a12c482936eb85e682ba47f953aeb85008262408620a31046882d44233134eb858d8376c6a5938eb820d8326c14360a9b02438289c1fba231305068383416ea1d9691b5c235415aa35951a964d5ae1aba262a92b5c280413120fff13e58e85409120a8906d781094348e0e6e9535cc8541325326b856e8275419b93c6b85c98106c1a360a1b058d8101c1f4e14010c1a4feae1636045b0d1c4deae1636252093d5c261424e617c1177985d5c155d3dab84c98364c1c260413168a4e6ae1f560af30b2789752435718cf16a583ef41c263cca9355c26143f4d3aab874282de25557098906d38299c14360a9b066383f6c2ed138ab87e68e52a51570fff05f682c5c116e0b8f05f78117c197e0ebf05df8f8aa465709d5046a82b54682a34549295c24646825392b820d8326c14360a9b12c04f8ae12320a7f07d98d88a4c5708a304594e8ae1e2a0c95074a873842f8a0eeb06f582dcc15e60d73044586bc44d293fcb9d4086bc4506537cb8841828024f970989077482fa4159133cb87ff824e41a722ef3072c85d5c1cde0daf057283e5421020ba50c1484b024d97313307ca4eb2e14022ccb082385d047f693ccb87fe83eb259970f05186a4d32e1ffe097f05bf82adc33f20d2e9065c3ffc12fe0b7f1ca54dd2e769615970be04ed2e20ae15970e8787f3a46970a9f1ea5c3ecc5f692d4b87ee8338c24ae08ac9ca5cffcc3df209ab05d583eac14e60b730579837cc1e160cf31e254892e130a14329e25c4f8471a52c4b84c282ffc1f660ca512b04a12e16362e0c9825c3834141a0939069c82e8408420e409dc5c229476160ed518458ea2c15123b9504c48106c1a360a1b058d82e6c1bb6043119b9828c27517098905ad8236c14360b1b022d810c414623f7506d484e626117048905ad8236c14360b1b020d8b8327617330b04c28542a6617340b130582a2464160a8904c28262425aa1223052d82b2411360fa908e64982e11b60b1b04c28510264170edb050d82e6c130a12d49a05c106c2a2223949c05c28041312041b076d87cda7fe72f811e594bfce6de621129bf9c32bc636a30349df9c34fc14da08be99f9cb85414020fdd068d82a1c084e2313050683834196a0ab5150a4bbce229e0d389b79c3b543af526f390a9833541daa140107d9826cc17660da707d38286c16360b5b079d8121c1a36042711b982f3450e633b299b9c28a43c45237386ff895cc16ae04370b3b495ce62e60b8f022f855b262e73a7304a782d7c15a238131a09810fa74e72073048282c1450e638731f2a824bc1d1e1f7c9c39c5de46e292873850089ecc1fb92073850083f74476633b313d9c28d41c6a381316294cece732a156c91d9c327c79662ac11d4086bc4732a35531f598dc5415ed3eb3850082a2409120d3f0e3a88c4c1f8219469159c4bcc63a53cb39d408dccc172a1ce10675837ac14e60af306f98222c7fc9373394198526476670b0b0445829cc15e60e6b06f584ca26a670df3076582fd474660df49899c2d2c11960a730479826ac16d61e2e9d19c100413a224d30768488ce1d120f9507728292414a60e1d0d944a0ce75022bd30539837cc1cd63fe5023187d5411152bd38585833ac7aa523d3845383a9c1436089b05e382aec4b1929d387e98c05263a70e070763871441bba098905c98805422620f330e9a48b4e1b26099305718238c30f124d385608830271a714991ff24a34e14020d1b065d82a1c084e1e6f072088c4c6c6a0e3899a9c109c154e12209ea9cff943a5212f89aa9c28041fba0a35071a81034133d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c9f82368e27c087e24b49c4fc2b447025289f847682a7c431d209f84c483ffc11920c9707cb8115c6aea351e998fc2464426a0e5706528f3d26a3f226f072b4947e1eda32ce9c8fc3db442dd291f84f689f3a623f2d6f10b782fdc1c32296e9b0fc27b442dd261f84c4827b4783e0cc906cb885ba783f2d6f11b78ffda683f0aed1bb74907e172632ef1af783d4c11a63bef051f8ae3c1f663d769df7c2bd464723c6f07d9850cc14da316e9af7ca7bc4bdf0e7f07d98fa8253df3f6f057a8c8e451de0a9f07d98d6d411ee0a6d1ce04cbbe1ffe0d7f07bf8107c157e2c37057a8ddba51df3c6f162583ecc506d3f6f93e7885bc127d376f87ff835fc1efe0abf163783f7a46df0dbf023f89f3a5adf0fff020f8247c113e27ce94b7cee2c17ed316f8a8d83cfa42df0b9307ff8b1bc16a60457073b83dfc12322c4a9137c3294649d3c6f872b8ae3a58df098518374d1be17260ec707d38b44c38a1306f8500826241ffe26af05f083f8411920c971f578235419aa0bd105cd8296c1436089b06d38271c6e193eaf85e88116c16362e2e9357c3ffc455e0eb7020f897aa455f098913e782d2412320d7707d9832941fba291509d282c6c1d8e0fa70e28837741f0615d9050683834224a08a7049c834e414360903067e8a0d25c5f0fdd065d82a1c084e231305068383412720cb519894d0be14020d6504c88fec44941302f868d82cec197604271d654df3e41f60ac893e7c9b3c17be2c4f066383b1c14360b1b020d82f1c150e23131807838341eaa28d3075a86eda4d9f2c0f17a783bba559f091917da4cb3e14020fdd07ff828d41c6a0aef052f8257c12322c529067cae3c1f66207697a7ca53c6a9e2b4f1d278cfca569f098905c9826941b4a091911a54d53e11aa0ca5054f8cfca529f098905c983fb4083a091918278893c15b93a4f856a8d054509d324f87d98fada449f0cc70a3d88c4a589f098905c983fb4083a326a9427c275468a9304f84c28c9ac198e0ec7050d82c6c0836300e95c7c2ffc1bbe09ff16074f63e5156141496c7c246417fe0ddf04ff834fc1eda33f290c7c34fc12322e8f90db8c78c1a061ef904c2826ac17560fab053982dcc15e60e0b07c583c2c1dd60cf31d874bc3e515617f10ef88883a761f196b145585fc43be22c87023782c94441e0b6f1edd8395413661401151d8f1ac1b4e042f050d83cec3f85220f94558289466cd2c0f848c8bfca681f28ab07028241448ce0cae9807c280455ee0fdc9ffbc28041fba28ab0659873841dd60b7305d58c3dc13fe0bff06ef8246479ee0d030f7c834fc130a1781058d8346c55ef0cbb05438109c45253cf793798a3dc130a2ae71fed8914a51ef098514294c3de1fba2a77075e83294123209851ebb828fc3df221770a194f5de14020f830a2082c6c1a360cbb05438c12a42ef0af51f86829b426760f3e933bc3474576a0bdc953bc3f7440ee0dbd048c83294130a1147132a8229a50ef09190da28c0da40ef0ca51cdb4fede1ffe0ee7046b83c3c1f1e0a4f06a78233c159e2db787d98329411da39b7848c8b4da536f09190fc84c6de2e8a1c5090dbca2ac68f53eb7848c8261479ea3036935bc28041312093106988a48412ad3cb785008262412620d311cba8255a516f33f5065388834123608fb1e9a4dcde14020989149b8261412620d3119068255a5a6f0985181b4d4de1c620f67048c8a4de194a09851373484de16b608db050d82c6c1b4e0e071b964a8de1fb616f7054d8299c62292c3787ff8a2ac1fbe295b19724a0de2a9e2ae6981bca9ec632e0bd50647888526faf0b0d15eb8d7544a692bd7857a8bd5c5bae0e0f1d844b75e14020fdd14f382c641e320899064c82a041d0208bd055e8fd5c1c123b5718e982c6c1cb60cfb058383c1c168e09b51bf3833d27eaf22e705bb4bd5e51560ce717238379a76af0a0107ee8c74c16360e5b065d833ec160e094705a38109c154e26ab058c83c6411320c990540822f41c1e09b5122b8df9c1459245798e982c6c19760b4707a38109c154e0a0107ee82e4c4d560b19078c810e41a0626f305368859c131d299785368c79a632f0a0107ee8bb9c602e0a35071a834d4082e043705af8dc5c4de62c171f8b8cf9416360b4707a38e59a7e2f099f1f4a8c74a6e2f0d0318e982c6c150e0b4707a382a9c1fea0d9304cf87be413560bab07d5829cc16e60af3070583c2c19e60ee304d78d05c582f3c71067b4d05e515639670ef885fc4590d3017850083f744a6a0f190fc84df9e1726270d1b298334408aa0a151fdd8334c1ec62d2104a28b19a53cf28ab10a34c79e5156215512ea4fb9e154e26aa9773c2c3c11de26e79bac8c95275cf28ab12334ab9e45660ddf1d2a48b9e78e20fdd06de82ef4771524e78c138eaac16360fbb065d8246c1fb20f9b05038374413f20dd499b3c10041d1239ab0484835c41ee226209cb3c2e4c14da0d9f10b3cc48454ce0bdd07968331c1ec617389533c2e4c163a0f1d15558334a58cf09890514839c248cf0fff135383f1411aa0cd5065282c9448a60977052b837fc1dfe08ff023782b44734e36a710134e69e2fe20f0b05b982eac3df238131b53c11b46fe526a787ff8851c12ee0a5706ff83bfc11fe347b048c89f1c1a0a0995054a810bc6de6251302378e09c081e303b068189fb43f060b1b06ed838ec1c0e2e27050a8a63457192e2784c4837541aca0ac907a8899ec1ba20a91053c8e02c35720d389c13c809c08da207b1df94809e70261ef907d58793c592927c79ee38dbcc60760d031fd589fb27b8f3b471c098340c3df209ab05d583eac14e60b7305798382c1e160cf30bf8877c4590e046f1ba38baec16de0a251cd5824247c4208bf073688d1a6e8f14011bf683e9a768f046d1df98dbcc468f3e1317dd810c4367a0f5106ee82f741f3a247a90a3cb91c69d62cca9723c3ffc15a22ccb058d8116c1bb60e3b04dd825ec1c0e0fa7188a8e9ec12fe0b7f044b82adc5df609f707ff8881c08aa348702368e04c3df209ab05d583eac14e6) (ReplayFast.packedGroup 6 0xcff3550825fa8e230fdd05c983ffc51566011075e8290c1ea608d306cb83edc1afe78c12be08340ce22217f1078582dcc17561ef930005c44645be0a3f0f7c826ac17560fab053982dcc15e60e0b05a582fac1e160eeb0679877c45156091904c28e5841b26099306b19c044532e0f3f0689835bc1dc60faf1119824547b1d7011871283b8c1f5d601185c983ffc8ac273e105a98115c1cee0f7f08a38229c14360edb0f10826144ac173e18500826241ffe71e10520824c41a620b3106a482d241d6e0bb72be08340cd3c35e6124f0c85bc1a6d71e187ff8a2aceac2097f064b8107c12be57c10681935843df20f0304d5836ac17560fab0539825cc16e60af3070582d2c1c960f0b06c583bac19e617f10e70877c41ffe28ab04c28a79c1a5e536114cb82cfc319e3dab058d8229c1d4e0fa7050d8226c72560bc7055d8cf2aa6c30fff0712828941b5e0e6f17ed88b4a9ac30fff38b05d586131267a10464889ba8ac30fff078b832dc157e047f33d05c58642de0fdea8b0c711c1dc608fb1a9a8364abcc328ab0f7c835dc13560bab07d583ecc194a0a7305b982bcc1c160f0b067993e843be217f1047682464130a7fa107128289413ae0dd73cd089bd416360e0707d38a2dc636d7fa194cb82cdc502a346ea7d0c255c1c320ded1b9b59e8613120b933f5083fb4083a0a5f073f83ecc194a08ed22d08331c1d8e0a1b058d82f1c19763ee6a2d0c24641db979a187ee8331c1d8e0a1b058d82f1c154e2a6b19a95fa8654f656a1078f82b7c64f60dfeab50dea8417ce2db7052b5ea8695420e1f3550cb6dc1dfd4aa184c482e4c5156752104d28369417ae0cef057795f041a064321319087be4153e09ab05d583eac194a0fb3053982dcc15e60e0b0785833cc2fe21df1048c8f52c130a046d06ea8883c52760a6eb190cae7c1ddd4321847b83864153e0fb306f68bed2ea434e21057a90484ef82692116db8377ad2432db71e378246408da2e8eb090dd08417254121821b825dc1f6608ed1a9b53886ac424781049b55886f442099f1e5f8fefaf443339f074f89b3c08da289eb910c101c1c0e0907050d82c6c11360bc7065d88f6ae8430fe506698238c1fba2fdb054983314122608c50562824e41e760a1b057d82f1c30b22774bbe0cb6dc13bd57c1bde091f02cf830a9f15c751f0615a273c0bde0c280413120d81066488e7ae7830a0104c483ffc51567b810659873841dd60b7305d598b0414820b4907a483d5c1d6e0fb7073b835dc123276c10236827b47026305ebb60d9b0458de0d36b360ce04c130a0ca5135b829b495830b37129082c6c68dd62c1a5208a9ec7026046d36a082464f18270c1054f839fc571d78c185c983d4c11a60e971ffb5c306be820be7020b8345c172e2936afa0c2e4cce827b4106a982d4c7fed674185778297c61ed7b4184c482e4cc68230f707f681074f201634184c482e4c134a0da51ea55b5061ffe0d7f07bf8107c12be0abf047f9a90414aa0d55046a82b546a5a0a191f5683b6c1bb609f7050d82c6c14da08a7021384b7c167d6a4186528e06a94830fff3e208257c1fbe341f047f5f1061232544104478363c1c9e3dbeaa20d810417ce0417068b83a5c172e0a57070b827b438dd604187ee93e041d7a0a3f130f827fa9f03578107b68c17aaf033c1f076f8a17a8f0322bf04bb5ee061402098907ff9dc0414820931069882cc41e620b4907a483d5c1d6e0fb7073b824649e020af51f86835dc08da0fb32c408255c796e0aa505ad83d6c11b60adb050d8246c16360a9b057d82f1c1e4e0d4707638269cc9020bdd06ee8d554172629d30879592061fba171716a583ef2b1030a6d059b83f7468de0b1b05a383d1c084e0aa70652886aa9e032edf069b5dc061726470107a9978028e03098905c983ffcbc020fed020e8363c14be0abf023f82464477e0af51f86839fc08da0fb33c80c3b74198e0ec7050d82c6c178e0cbb0553832944d555e01b3009a8041aae0d0f07278bbfacc030401070082f9c1d2e2efeb500d8804086e0aef07af8bbfac403317f2e00836dc42fd5c0185c983ffc800208d306bf827fc12320fb3300082614194a267706e68907ac00322df051f5000642fe3fb704c482e4c1ffe2eff04d2836941a1e0cef05778107c113e0a9f165f824641f66046d17da4bbfe1ffe2aff07bf8225c68fd2aff848c893fc17aa088f076f889fc1bbd24ff9fbf82d3c19be2cbf02368b12a7eff237f069e8277c1f6620770236827b44569237f9abf8a9ec593e20ce9abfc2bd452fe2abf06674a5fe50be317f82368b2fa42ff040107ff82c041e020bd7055b811dc12ee227f965f83ecc08da20769a3fc113c1cbe095f161b8b2fc15ea32be9fdfc38dc1ebe37bf87ff8b6fc14be0abf023f88efe757e0bde9edfce47c151d2dbf87ff8a6fc12be2ebf07ef4a6fe5b1e0aef077783db45add2ebf85c983ffc67be325e9d5fc3db44f9d2abf857a8d87a657f046d10b748afe13da226e9e5fcc57c523d2cbf87ff8e4fc15ea353f105f8fc341d6d20bf87ff8dcfc7e1a0ab69b9fc3ffc7f6e3f0d06bf83dfc083e095f055f8b0da6a7f0fff1f868225a727f0fff151f8339c082e0d17044b83a5c1c2e361f052b4a8fe1ffe303f05ab810dc1e6e0ab706db8e0fe126e361f04bb4c0fe1fba0b9307ff8fedc60be2ddf06de8254c67bf0d5307bf8d87c17fd2ddf850083ffc5ebe3d9f1b6f829041d6e0fb7176fcd87c1aed36df87ff8cb7c12be0f5f14af4cb7e64be22df85c983ffc11a60d7f04ff83ecc13da0ca5048c826147aed2f5f87ee82e4c1ffe28ab10af83af41ea60fb706bf827fc13da36eb188f4a57e1bbe315f84f68cb3a42bf0a0104c483ffc64be0a4107a48e47c1d6d325f87ff8e17c12be0abf047f82bb442dd385f87b68a17e659e27ce982fc3ffc1fbe099f051f82f7c1a6e093f1e4f4ae7e4a3e339f87b689b3a473f0d97104f4f67e1ffe0cb7052f82afc1b7e047f073f8ba7c7026291e974fcfc34147e0eef05ef8385c12322c9f13794f27e4d9e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x28ab057a8fc34404e0a9f068183abc1f660ca5391083752a5e30ded054f58bc6b9e20af50476933c2b9e30f6d0476834fa99e30bff1a0799e82a9e30fff06bf823b413fd78f185c983ffc9162477107a98234c1b2e0fb706af82bfc1afe5e3105fb8386448a6224aa3b8c3ffc9ae20f8f07cf82afc1f7e45612f18838141dee09190452897ba9ae3557107a78fedaaae30a0104c483ffcece20a4106a482d24146e0eb7053b839dcbc620d77122983ecc9f41767187ff92ec416fe0f7f064b8107c1cbe095f2f18827dc143232e5055282614546e7071072a82d54426e2d5b05448122416361d4718175c1c61402098909f38545c22ce0b1b05448122408b6227b35d8836a415e2367b1b905aec66f9e0988a5d8c28041312091924d883e0417c20fe107cb8115cd3620e09072b8261448a60fb31b905a6c6a66208e6a4d8c2614fd620aef056f83b7c419d7eb1bf189eac419de08df066f8c9946de6207715735eac613120b932158826941b4a089f1ea599f02856356313a588298c7716533107fb5d2c6cf4209052c58989446de637d6ac58cd03c1f6637d6a458c10041ffe0d01067082d9c19ce0be7020b8345c112e0e9705cb99e841c0a090506f39f8c475ce0e16a998c3ffcbc620bd5050b828dc191e0cef07cf8397c1abe0cdf3d5083814120a0d05048c8c9946de6287715735f8c615ea216eaf18d18c47f6e56310652835daac630ca5073f97c428c630a0107ee83ffce0a20e05048283414160a0995054a990c41e320a4f06a78233c536d643187ee82e4c1ffe74d1075e83d0c11860cc307a98234c1b2e0fb706bf83cbc1f9e38a1048c82c6c1a360cbb1be5867f43f6a0b9b07cd8286c12360edb053d83eecb3a20e5505aa82fe417b20978ace8d87443ffa040506b287a043ba161d184c481154082a31cd29688286c17360bbb1a17825e415920bd904ed857cc12360e7aa968c26241db60a7b0564857cc13220bd912735d3461ffe78d1055f824644bdd78d187ff8a2acb8a2775107bf8325c1d6e041f04af834bc6ede0af513535dd46140209893ca88290412620b3105a4839dc19ae091924f0835dc1f664ac11455829b47026202706819458413ad795185008262482a20be107f08232408ae331ea0a8dd94415de0edf06ef83ecc736d765184c482e4ccf820fb33928826941b4a089f15675c94612322561143b58946127e09191b798ab9ab8a30fff14558265c176e0e1f05af833fc12fe0b2f129589a9c087d705187ff8fedcaf224f9105218265c176e7710a7c8d5f041a066790abc8c36fc8ac167918500826241ffe4d910520824c41a620b3106a482d241d6e0fb7073b9a7829b230fff3cc8835fc13fe0fb323885e64617260fff145597c448e220cb3076a83ecc1b660eb307bf8325c083e095f06698369c1f4e0467050d82c6c11360f3b068d8109c6ede1ef90781826ac1b560bab0539825cc16e629e705a58392c1e160d8b069785fc47cb633caaf88c3ffc11fe0e5733e05dc461c3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8ed073f512261ffe488904af823b41bbd488987ff953c4b612093d053183c7c16fe67a1070282414115e7df1071f827b41bfd5b0987ff9dfc412fe0f7f044b8107c1cbe0fff3a8483f7c15da37beba84c3ffc65ca0ca504c28a79c1a5e09052be08340c3df209ab05d583eac14e60b7305798382c1e160cf32104828646a5a09f706ed8bc3c1636390d07375082617260fff145583bb413ee17f11787877c41cde2c871c868a4ec1b5e0b1b07718bf6c1f4e311505499848414261834bbf8defc419de0cdf10b299e82f7e36df105f382e5ccf420e0504828379c355e7df1945582bd448cd6df184c482e4cc5e209a506d28387c113e67a1070282c14132a0a95048c94bc411ee4ef107b683bba9de3) (ReplayFast.packedGroup 2 0x54f60401074483ffce3120f010718836241ece0b5705eb810dc1e6e0ab706db811dccf420e05048282b5cfbe2383eb8c4c3ffc8d120ea507f383f5c1bde0fef050f8347c163e2db7064f51a261ffe78f102369ca246eea0a4eb944c3ffc85123575064b50a261ffe4c89075b823b41aed4c8987ff91224157e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b61 : f 61 = true) (b63 : f 63 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 84, 99, 113, 120, 123, 126, 136, 145, 169, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 123 ||| 2 ^ 126 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h84, h99, h113, h120, h123, h126, h136, h145, h169, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b38 b42 b49 b56 b60 b61 b63 b68 b72 b84 b96 b103 b104 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
