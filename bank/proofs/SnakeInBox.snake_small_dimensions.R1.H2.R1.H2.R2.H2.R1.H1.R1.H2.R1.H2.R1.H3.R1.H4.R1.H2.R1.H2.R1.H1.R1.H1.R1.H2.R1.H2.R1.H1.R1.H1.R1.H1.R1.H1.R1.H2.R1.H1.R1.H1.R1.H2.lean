import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(11,true,true),(11,false,false),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(11,false,false),(31,false,true),(31,true,true),(22,false,false),(55,true,true),(59,false,true),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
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

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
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

end Packed34Bank.R1

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43432789794823) (leaf 81605370651179753903570950)))))) (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 97316511015053) (.fork (leaf 88520417976457) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346057) (leaf 48932092846089)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1335331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126943852662114104741478532)))) (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317)))))) (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 61026049810471) (leaf 61027123585067))) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 33538661834773)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 34638307680279)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565))) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 98531217821735768226848834) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 128106595147913) (leaf 128106595131529))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 59928551661581)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 61028197556239))) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 135804116164807)))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753))) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 136903762043081) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690018385))) (.fork (leaf 53332555800657) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15504007363) (.fork (leaf 15772442819) (leaf 15772442787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 62129722695761) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 113039213253971786519593046))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 2039929) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 141303956300009)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905775456441) (leaf 136905641238745))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 16846315739))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768221) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 140204578889967) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))) (.fork (leaf 4407731) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424133) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4424145) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))))) (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38656098346) (.fork (leaf 39193231434) (leaf 39595999320)))) (.fork (.fork (leaf 39998783592) (.fork (leaf 5046837) (leaf 42149421623))) (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 5390985)))))) (.fork (.fork (.fork (.fork (leaf 5472915) (leaf 45639508545)) (.fork (leaf 5653161) (.fork (leaf 5735091) (leaf 5817021)))) (.fork (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197))) (.fork (leaf 50606170703) (.fork (leaf 6259443) (leaf 6341373))))) (.fork (.fork (.fork (leaf 6349397) (.fork (leaf 1275158531) (leaf 40133315338247))) (.fork (leaf 40133315338245) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 114909770817673))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 57727112241161)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 130304812884139) (leaf 34637770743823))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 93091568007182266614972436) (leaf 134702859460787)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 131781917195880447467618452) (leaf 65425170161687))) (.fork (leaf 138001528610971) (.fork (leaf 56630151028807) (leaf 98530627489893313900199942)))))) (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 57729259986953)) (.fork (leaf 57730333745221) (.fork (leaf 110514274869385) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 53332690051153) (.fork (leaf 15772475619) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876743)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 66528440393833) (leaf 141303956283609)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 115457138711701987074490430) (leaf 4342041))) (.fork (leaf 4325659) (.fork (leaf 4325687) (leaf 4309319))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4227445) (.fork (leaf 4358521) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407755) (leaf 37716295688))) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 40133034092)))))) (.fork (.fork (.fork (.fork (leaf 40267268206) (leaf 4964915)) (.fork (leaf 5046879) (.fork (leaf 41478251061) (leaf 5128809)))) (.fork (.fork (leaf 5145195) (.fork (leaf 5210739) (leaf 5292669))) (.fork (leaf 5374599) (.fork (leaf 44297167421) (leaf 44834103871))))) (.fork (.fork (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 5571231))) (.fork (leaf 6161127) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))) (.fork (leaf 9060786307) (.fork (leaf 83022322917507) (leaf 83022725570691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541129293829)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 43433863536647) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 84023517546404981246148614) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))) (.fork (leaf 22542605918217) (.fork (leaf 57728185999399) (leaf 57728185999397)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 129363770408741611182047396) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 31339638464533) (leaf 65424767508503)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 66524816023593) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 55531042086981) (leaf 125907571875973))) (.fork (leaf 56630151012359) (.fork (leaf 57730333745223) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 51132458688525) (.fork (leaf 59928551710733) (leaf 59929625468941))) (.fork (leaf 52232104534087) (.fork (leaf 52232104534031) (leaf 64327403610181)))) (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 66526963769429))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 53332555735073) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 65427854876711)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 64328208916533)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528440164409) (.fork (leaf 66528305946681) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4243733) (.fork (leaf 4260127) (leaf 4325683))) (.fork (leaf 4276537) (.fork (leaf 4227397) (leaf 4292941)))) (.fork (.fork (leaf 4309327) (.fork (leaf 4325715) (leaf 4309347))) (.fork (leaf 4211047) (.fork (leaf 4325759) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 17 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩, ⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scCapC 17 (by decide)), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩, ⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7b07bb41dda06ec1aed82bb00bb439da0cec04edc11d801da1f6d07b603b6c36d816da036d0eb606b6f02b60cb6825b402d83cdb07360336869b414d804db871b031b408da086c006d87eb03eb40f5a1bac0badf01d60ed6836b40b58335b04d600d687ab41d580d5b86ab02ab4055a1cac0cad812b022b4015a1f2c0f2de072c1b2d059680cb074b60d2c052d0496804b078b707160316868b41458045b0e160616810b020b7e002c1fcd07e681f306f360bcc03cd0ee68373017370ce604e6807343d981d9b03660d6682b340598399bc1998099a08cd00660fa6c1e980e9a1b4d05a601a6e1d4c0d4d02a6865302536014c1e4d0726819306937c1498049a1c4d06260226c1098009a1f8d07c603c6e1b8c0b8d01c6876303636058c198d04c6806307a3783a301a34351a0a8c028d872303234091a088c008dc3e181e1a070d0d860586c06183a1a0d0c050dfc1218021a1e0d07060306c3418141a020d0e060606e040c080d000687fd03fd607f41bf505fa80fd077d7837d017d433ea09f401f587bd03bd40dea1af40af5c05e839ea0cf5027a047ac01e83eea0f7503ba0dbaf82dd00dd43aea0d740575865d025d402ea1e740e75c0ce834ea0a75013a0e3ac18e808ea0875003a0fdaf07da03da86ed41768076b0eda06da816d43368136b806d07ad41d6a06b41ab582ad00ad43968196bf025a045a802d43e681e6b039a0d9a82cd406683a6b834d014d4126a01341e35838d018d4346a0a340235e1c340c35021a820d000d61fd40fd503ea86f502f5701ea0eea837540ba833ab04ea00ea87b541da80dabe1ad40ad5016a87350335604d408d5006a87d503d5703aa0daa82d5406a83aab06aa02aa8655412a802abc3ca81caa06550d2a052ac04a838aa0c55022a042ae00541f9507ca81e506e560b9403950eca06caff02ca0cca8265403283d2b074a034a86a541528052b872503254092a0894009587c503c540e2a1b140b15e03141d15068a81450245601141e15070a818506857050a010a870541828082b040a000a87f941fc80fcbe1be40be501f287790379605e419e504f2807907b970772037286b9415c805cb0e7206728139411c801cbc3ec81eca07650db205b2c06c83aca0d6502b20cb2e096401650f328399019961a640a6501320e32fc18c808ca086500320fd2c1f480f4a1ba505d201d2e1da40da502d286690269601a41ea5075281a906a9782a900a94394a0ca404a58229002943e4a0f240725c3648164a03250e920692c0a48124a01250f120712f818906894144a02241c25830901094104a00241fc5c1f880f8a1bc505e201e2c3b881b8a05c50ce204e2f00e20f6283b140d88358b05620162873141988098b8231003143e8a0f44074586d102d1406883a8bf835101514328a094401458791039140c8a1a440a45c0488388a0c4502220422c00883f0a0f8503c20dc2f05c201c2876141b080b0b0cc204c2806143d081d0b81a106a14150a02841c85832101214110a00841f05f0782038286c141608060b0e820682814141208020b8781038140c0a1a040a05808107014180a04040805e00041ff907fc81fe06fe60bf803f90efc837e017e70cfc04fc807e43df01df3037c0d7c82be00be7e1cf80cf9027c823e003e61f780f7903bc86de02de701bc0ebc835e40af032f304bc00bc879e41cf00cf3c34f014f202790e3c063cc08f010f200790fdc07dce07b81bb905dc80ee076e60db805b90cdc826e006e7c3d701d7206b90d5c055cc057039720cb9025c045ce00b81f39079c81ce06ce60b3803390e9c834e014e7864e024e402721e380e39818e068e4147202381c39c187008720839001c0fecc1fb00fb21bd80bd9ff01ec0eec837640bb033b304ec00ec87b641db00db386b602b6405b21cd80cd981360236401b21f580f59e07581b5905ac80d6075660d5805590cac8256005670f2c072c8196434b014b3012c0e2c8316408b010b3e00581f9907cc81e606e660b9803990ecc8366016670ccc04cc806643d301d33034c0d4c82a6405303933c193009320899004c0f8cc1e300e321b19058c018ce1d180d19028c8246004661e180e19030c0d0cfc143004321c19060c020cc103000321fe907f403f4e1be80be901f4877a037a605e819e904f4807a07ba783ba01ba435d20ae802e9873a033a409d208e800e9c3ed01ed207690db405b4c06d03ad20d6902b40cb4f825a005a43cd20e680669869a029a404d21c680c69c08d010d200690fd407d4c0f5037520ba901d40ed4f06d402d4866a4135003530f54075481aa43550155380aa072a4195204a808a9802a07ca41e500e53f86ca02ca406521d280d29814a024a402521e280e29c0c5034520a2901140e14c18500852082900140fe4f07e403e486f24179007930ee406e48172433901393807207b241d9206c81ac982b200b2439920cc804c9f0464006487d241e900e930da405a480d243a901a93815206524129201481e4983920192434920a480249e1c480c4902248212001261f880f8903c486e202e2701c40ec4836240b10331304c400c487a203a27e06881a89054480a2072260c8804890444802207c270784038486c24161006130e8406848142412100213c3c101c1206090d040504c041038120c0902040404e00081ff107f881fc06fc60bf003f10ef8837c017c7c33e013e201f10f780778c0de035e20af101780e78e0cf004f10478803c07dc60f7007710db882dc00dc7875c035c40ae219700971805c079c41ce206701a71c14e004e21c7106380238c10e000e21fb00fb1fe07b01bb105d880ec076c60db005b10cd8826c006c70f58075881ac43560156301580e58832c409601163c01603e620f3103980d98c166006621d3106980298e093001310f18838c018c61a300a310118870c030c7c0860106200310fe807e8c0fa037a20bd101e80ee8e0dd005d10ce88274007461ed00ed1036886b402b4780b40734419a204d008d1803407d441ea207501b51c16a006a21d5106a802a8c32a012a201501e51f83940194434a20a50025187140314408a208500051c3f201f2207910dc805c8c07203b220d9102c80cc8f04c800c887a441d200d230d48054880a443920192381240224401221f100f1181c406c44162203101d11f068802888244402203c2307080308868441420042387040304408220810001187f803f840fc21be00be1e03e01de106f081780678609e001e10f7083b801b870d70057080b8439c019c302700470803807d87f07b003b086d8416c006c30eb006b08158432c012c38058079841cc206601a6182980098438c20c600461e086000610fd083e801e861ba00ba101d087680368702d00cd08268403403d430750035086a8415400543e1ca00ca102508228002861f200f21039086c802c8701900e90834840a40124300900f10838840c403443c144004421c2106100210c104000421fc107e003e0e1bc00bc101e087700370605c019c104e000e0fc3d801d8206c10d600560c058039820cc102600460e00c01f4107a081d006d060b4003410ea083500150786500250402821e400e41819006904148202401c41c18800882084100200fc0c1f000f021b8105c001c0f8760036040b0219800981806007a041d0206801a81c150005021c8106400240c110001021f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32698ba187cba44d31f9d04498308c13060b831c34c33741a8608529834c337416860d1c9fd4c31cc2c952fa986d287fa4192a3ba98b95822ac17660c730ff58592c65520c3892d4c2f8c6652099a94d4c2fe43e5d31a985d985caa43532ba10b954faa61c3a0b489754c2ecc3f66094b0fa58aaa63d720c789954c7e7415fa21c89e54c7ecc2cd52ca98f75827ac17661fb30435859ac17ea0d0c9f94c2d242ea20b809b94cc4243fd527298f758d7c417d52b298f3282ca266530c73052d48ca618e60dea9e94c35943ef12d29870282ae26a531ef51294c7b6c150d39299e088ae0252530c3b1894c28ec3d8e2b809f14c3004510216889b14c36cc170126298bb18234a745308010fce85d6416b20cdd05c08286c48531e730b394e0a62fb60ca719084c0a610ba0c3b13e4828ec3d8e1fdc93e4c324c2db60bdb1f9887b6c2fb617630f138329c11a61fa30f894c72672420bc890e4c27f419b93ec998088292a5d9316890649832741a520bc90578820741bca09650fe98255249931feb066e4e3261766169a9464c7f34125930c985e6883261aa216b09fa4c200412d20c950b95822ac17660c7306d98592c2c7235498fd08598417013949860082174524228891b4487f142d5e3189138082ae46d820d7b05bd87dec3db60ddb041d85b6c198e1f27060382c9c3fba27b105e285d0412de32110631820bc122631e10ba283084170931899d4487a643db61e3b14384da2610ba0add11984ea262db623310600826643d3217410b5785b641b8a096e9444c217463e233b1180485fa442121e3b069d87b6c2fb60cc70f938349c3fba321104de829b43e25310985d987baa421336c113d88ed841a9e09691050832542f061f2b070f87ecc179a1f4b0b5885c4418f1300993808c6046d822cb105e68373412d20e1f068f832542e560cab1af8c2ecc14e61feb06cd8c48263e3083d157889c0415720d7b0f6d85b6c6f612af18600821742fd235710f1d834ec3db617db0b6d8331c3d0e1fdd04ec82df42e820c990b108353c19ea09830fa6882826ae30c01042e8db0450e209d906be820bc63c20a210ba085b6c17b61edb0bed8789c194e32111238c29b42e253871929085caa50e3085d0fee87b1c14760c3b1bd8caec4596127b1906082ac457630dcd1fa04cec610021f9d0bde87b6419ba082f04b78206c3f661ef30565820ac786136b18f4c85a6475631fdd04ec85d0265630cab0611829cc1b352cb1860082ac42d620da10ba08294448220d4e9f98c5b6c17b61edb0bed8789c194e3331990885c4a46630c01042e82f143f8a096f0b5785b643db21fdd066387b1c3db60a3b06bd830ec157216990ba04f0c6198609f9062287c843da13831990887c4a50631741062882f2240631f9d060f82b3412d2086d1490820bc6da20cfd0f7e833743fd6081b05d987ecc3dd60aeb05ce8330c1a3936d186008217460a20c9505e287f1412de16af1ea88353c5d2208990b2c85b643db231811bf085d04107a0a510fee8b98463c13d51840087e7478a2225105d9836ac2e860cdd1bf08206c3f66084b066c821843d421e749128c8e843f393c5184c18308c4142169b058c82ecc54c13051840087e742e5608ab065582ecc18e60a7306d987fac2f560d9b061185d0c19ba0d3d04ba8864610c21e6105c04ba462d120bc50fe2825bc2d5e08990b3282ce41af60b7b0bbd87b6c1bb617db055d833ec3e4e09fb0f83836e464220b7904aa879441bca0bc89a88cc84412a925118fce85cac3e560bb30fd987fac19e61f4b066e85e4413061e789908c324c136634109e08cdc042d8d2c11900882baa68231eb30469490462e2216511cb08848260231fb30fa5480463f66081a9ff0c5a643d323d609bf0c7e742e860cc3066e820043fd6081b05d987ecc1b561ef305658e28263c317310b5882d4413f20ccb056582ecc3f66169b040d8308c4b822f409a70c5a243c76093b0f6d8376c157609fb05e48359416f127618b7685e7276c30c01042e8326415323d618ba087f746ac30c3b051d87b1a72c30e1f0f4d85e0c3f661f4b0f3c4b9863c7636618f6d8331a4cc30a010bc84e9861a7616b09530c20043f3a0db30ff582e042e860cdd04c18308c4142099b0f9e831cc2f560a750b90825d257430bb30ff54ce863f660bca91d0c7fac7d813da1863c829e42f06179092d0c7b042f2139a184008217417f20cc304fc87b441b861f21053c8353c153208990fee85abc3db228a104b74e286764209f89450c3714188930a18f6d835ea41430a79061187d2c6e431fb30f4d49c86127a0be29d90c7b44194209210f3a48c8617923d2186dc826ec107616fa9290c2ecc3f9539218f6d82aea52430bf904174c48671821f9c9090c29442ca20d4f070f85fe47b013a218661820ba544309d90fee4c88610ba0d03050187f72584308010ff58286c17661e730ba5836ac2e36169b0b39825d418460b810fe082f54106a0dc1063c87e0a4b831f9d04e68387c105e1e831f60c5d0c19b92ec184e688a026d831f4d0466833341a3e2281070f48b063f3a09750f3a85f5449830c7d066e4e30618460b430f4183372418317d11fa0c20bc5e830cc3068f4dd063f3a08fd0b7e8337256830a890449879b412da0d9c96a0c7e7418462941069e8c502528317ad04ba4c50619ba0c7d0bd6879d25c830a89044985e4c3f260b489520c2a243dbe0c1f05a44f10610ba0cbd042c4d1062d6227810f7a4e1062d1216b105588254417a20bc897c0c2ac42dea2781869d8ee062fb61e8695c0c21741c0608030fee4f606199a178306114d606179a16350f7a4e60612060c030fee4c60610ba16db061d87b6c14760d7b0f6382ae412061fdc9140c30042d120ab10b5885f443fa228818b28825444103174105e482f6c6e0317db0f5d49c0610ba1e3b069d87b6c2fb60cc70bbd82ae41672167d068187f726203080105448227c1abe08bf05c082d2410e6320186398222a44030a8906a785b3c16913401840082a241b66170b05c08297c1691) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82512e282ecc1896172b0b4d878e42c720c23059e829f417060879066e83254183617331a6a493d63f5a25d49c7ac354412a209cf12ba8213c6e6a0db30439859cc17660c730f3985a6c1ab60a1b17a2495d61c0a3619193a82cfa62eb09b50ba0485d63dd60beb05d9829cc3fd61e5b06cd8f35264eb0c01054485a243f5a32b50f75827ac17d60bb30fd9829cc2e161feb0f2d85a2c1b3622690fbe89ad41692172905e48f8a415761edb0f1d835ec15620da1065c49ad613da1fa504b8824a2656b0a8904498bc942f3a0b9d0f7683874143a30b585a48214c19162f358f3985d6a6e6b3549040049cd610020969186a8f0d43f5a25d507028b3526a6b3201060d494d62e8608c3149ac33742d060852909ac322c143a1e730bad8214a4c6b0a89044985c2c3cb622359d9282d22786b08010fd6897546faa16b11f748788417021661120a8213a6fab31e5170c85a3415761edb0bc348f5672422e189eeac200414c217a105c0497561512089306d9821cc17660c730f758222c1ab62f250bce82e7445ab272505a44f3566e822268966acd524109d34d586398356c10a538d58f768a35616660852986ac300415121689064e88d94151a168d0f1a82bb470aa3b450f7582ecc2e160b490be4820743e8e08c70f6d8376c2db60abb049d85d04179231e505e887cc268ab0b4904b88322270ab251504e789254768a1eeb06f582ecc18e60db3068582814692a084f1f4a8d65610021fad06448222416e21ef105c04fa5616061fc50537822642ef20ab9194ac27ec1bb60b7a9e4ac5bd477ca094c9a4ac20944129249584e289c54109e3b45104ac7bac17661feb19548aa924e2b0a250f778ed143f5a09f106f5822246a2b0c730685494564c2a08551b0c82cfc1c3a0d9d170acd3141a4a084e930acaf94482a084f1a6285e74175a28150fbe8d712482b0e051b0c8f712502b0d9d060e83874167e0cb50b2685bd477cb252906234af9659ca1f7d18f28d794104a084e9af2c38142d623ae505e287bba63cb0c9d0bb48b864103a0abb0f6d87d1a75cb0d3b1f7485f6c2db23ce58bbd832e259cb08250427838146c320b3f070e836747ecb1eeb05f582ecc14e61feb0f2d8366c44d123658bc387e1c3db60ddb055d824ec5c3216b10502838143e5e09cf04278d31470ca346505d987fac655233a49a32c382c104a23a49c32c2a244f4a32a9060d831cc11162f2505a449e9661d2169b05d98ce96104a25c491d2c2a243f5a2da58444832a4173925a5860082ae4197216990b6c85d027d4b0c950fc2824126d4b0b490f8882e02754b09ed04944aa963f3a0deb05f5831cc14e6164b06cd858e43c720c23053e82cf419b92f258fd6827b42f3927258f768ec96123a08529592c202c5c493325840082a243fd60c1b050d82ecc18e61e7306f98222c2ce62e258b18878c411220a911f944a89618020de1067087b84109e174104b485b6c13b61edb06ed829ec3df61787052388d14139e34c51ba28f716167e0cc30f974d71649d225c5840087e741b661feb0f2d889a413360c730b25878e42c720819060c82e043eb20cdc9a62c7bac17d60bb3053987fac3cb60d9b17a2ccaa444d137459e2c824c4768b168d05768cd163f5a179c91a2c3544140a17790fbc8599418b13945860085a243e9a08cd066682b342d9a0b3f051f8377c42f22e1911c28273c1aa20a051b0c833843dc23ee90ba0832c42db61fd10f6d82f243df63d2891c2cca1417420de10427825a4104a17c3142c820643c721e4b053982c2c3f5a0b7106444ca1610021f9d1b0c838143e5e084f1f0282c543e2a35690b858222c17660c73062585d2c183632a9143c8206418721e3906ac8230419ba098304bc4f816180239f91f74820942f8639b90fa0820642e8216db04ed87b6c1bb61787052389fe43e620d4d0b8e8f8a24ff32bf90b30878e257f30c4b052582ecc3f661feb0f2d8386c58b139f98b44878842fa216b504a68311c3db61e3b0f988254417921729041285f0c15123139040c859843c720c4b0b258792c17660c7305398302c2e1608ab058582d243f4a1671064a82c243eca17f090bcc3004157616bb0f5d87b6c1bb617db0bc38291c17b63ce91a3cc5d042fa216b504a64a1e63f3a16690f3487c546ad231010b858222c12b20bb306398312c18360c39060c8fb02737308010b448224c104a31d9189c8fba476721fd105e485f243f420b811880836cc10e60ae505d9831cc2e560d5b179cc325410ca273984618214a76730c010f98859447c52174104ed8376c148e171d06a64a4e62fda0852989cc2004151216890449878842fa216b505c0825341b660873062382ecc18e61edb0ba585cac11160d5b0f1d87cc42e22095105e485ca416921fa5064a85b9410a60b8314ecc2be43cf131d98400830042d121f9d04498e16417021e2104ac8fba42c720c4b052582ecc3f661feb0f2d833cc3e960e1b172c85d042ca21f310fe882f2417863269046185f2419ba08530bc88306410ca0978972cc5b6c13b61edb06ed85e1c148e2c591e2cc32d412992c598fce8224c1a623d189c2ccfa643f392859860082e841bc20ce10f708213c2e8208250b6d8276c3db60ddb0bc38291c3e5e08010fce8d26417023e9986d9859cc17661e7306258286c3c721639060c8356419b934998fce8224c12b2163906258292c17661fb30ff58796c1c360cb504a6824c47a330a8d05e18c9a4118609d5066e8214c18320da3045e4b866603216889b0cc5a247fd217d10b5a82534188e0a470f6d8376c3c7616bb11408c06616d2176905e44ffa6180216891f7488a0416d217691f1482f2415761ebb0f6d85f6c2f0e0bdb0546887a63c6a17409f74c30043c76093b0f6d8376c2db61f870ba08f3a63c6a165105464d3a619320ab89274c2ecc3e5e169b1874c308c13060b8317b4c7e741126174304618ada619ba336984298306c18e60d5a96b4c37b42f3935698544859a43cd20b4894b4c5c2c11160c8b05d9831cc3ce6169b060d85d6c44d1) (ReplayFast.packedGroup 6 0xaba9709c7bf418453613840482b124c270c01042e882f4553a225d0ba082eb42db609db05ed87f6c18761edb06ed85f6c10760a3b06bd82c1c2c8e0a270f138341c148e17470f5d82e1c194e0d470f6382ae4197217e91db0822641532165904be87b642f7a0d7d05be8f28c56c620e38fa68333411620ab106a88247c5c312b638b448f18c4ac62d230ff78c58c10bd25638b4487a7c2e7e316399088b8642e620d510f28835e42fea0bc904aa821a42e993c638fce8224c131a3ea30b118788c12460d230f4f822bc13de166f170c87d941b8a17310522835443f96163f05d985dac2dda177106964fa8e13860c9d169187fbc5c3217310558835447a453ca38b448270c193a097719088b8642e620ab106a8879441af217f505e48255410d2174d1e91c29b42f992d2386498f88c1aa217310f2a8b8645b3a09129f11c5a24192617f511218b70c18a61e5305b2826cc5c3209550ff2820b45047086905d4836b240470bb307054ff0e10020a8905088305c2dda09691cce85e7247870e0b0f844f70e7192170a96e1cdb0c7d860cc306174e70e62120b9c94e1c2e742f3a0e1d12364fb0e6422166304894db0e2d120c9312618f30c15ce20c3070b4f30e65fa300315a189df24987168906498335c146e20c384698b86453ba1731044e8ed0e3ca20bc895a1c224c528637830b418214c7c06175b10368d5a2528708930b4d8366c17660a730b858796c17d63569195e8214a44870a890449879b412da0b6d0f8f820fc3d3a2e191cce85c442e61378393be8cbf473061e57051b82fe4129a0dcd061187bf42fad39838fce8e20c14d21669044a8d5a42e620c230b8585c443dfa163d05d98a40c14d6246d05864e20e3f3a3e03195e87bac13d60bb30fd9821ac1136166b05fa892f417f20c230f7e858f44f9a29038fef82b7c1b9a094c9f01c224c10a61e5b04ad82ecc3f661eeb064d82e74497a0c1d05fc8bb746ffa1fde9801c324c126608c306178234a6ffb0a8904498214c3cb6095b05ad82ecc3f660a730f7582b2c19360b4b05ce85e74497a16b9123687aa455fb16a904fc4cbf615120893059285c943e4a0ca5046b8312417260d1f170c825341b9a203093bec2a243f3a0893066e87fac10360c1b05d987ecc18e6174b0f7587bcc1596082b064d8222c1a960d5b13de82c942e4a1f2504528329411ae0c4905c9820bc5c3239a11ca4880c24f7b08930b5c8e6f43e860cc304298795c125e356916b44e6f6100224bd05fc8bda4657a1669070a8d5a413f21f010f684caf6173a179d060e837b45dba1fde925ec324c185e0ac304998234a417b0c010b448324c3eda08ed0fa983324447a0d7b05bd87b6c1bb616db067d827ec2e820a51064c85cc42f2a263d86dc82de2747b1f090644834841701223d86008217415720cb91db0832643db20b7d06be85d0413b60ddb065d85d1c14120dac99eec30043c760d3b0f6d85f6c2db6177b1b364a77610ba28dd176e825f419712edd8600821746eba28dd055c832e419320b7d0ba085d3413b60ddb05234a37613860b7b16ae8376c3f8e16429baec217476c21fdd055c8c284198d235d8f75836341b392d5d8600835ec16f6177b0f6d8376c2fb616db04fd834ec2e820a51064c8a9b264bb0a3d0be9489761802085d06498aa742e8216db0f6d835ec144e1e27055c832e476c20899054c835f47e620b1316cec794c2cc5359d8449896763cb627389ccec7e743dd609eb05d987ecc3fd6166b066e87a0c1a192a9d8b448324c14a20c99055c82dec7e3a0ddb055287a9413f60b789f8ec30041af6177b0f6d85f6c2db60abb069d8ddb27a3b0bdb061d85f6c147627ec9c8ec7b6c3c8e0b47041682ab27c3b0d0d170ecf2a413d5361d86f082e7a4c3b0c010470837842dc20a1f04ef85f7c102e17411c0ec5b6c17b60c3b0f6d85f6c14761e2713f6c329c3d8e2dec95f6cdd0418da23ed8ff58c4242f392ded842e8324c7e6232110fb182d8c3e263eed8fee87e8c11a536ed842e8324c168e0cc70f9387ab43fba321105b182a6411a60ab90fd187dec3e262f6d841d82c9a6edb1741170c829442e612b6d86008217419260b230b9182f3c16261e27059387b6c107616db0fbd8d9b669d217409336c5d0413321fdc9536c23e42f2a17309136c37843fad3c6d866387f7258db1edb0f134d1b65c3217309236c2a2411260ded05f68c2d240db1e7306454feb61bb609fa97d6c2454102a094493d6c274c10a53bad86ef82f34631933ad8449836741c3a0d8d0686829ac2cd61e6b05d987ecc14e6170b0f2d8346c15b629cd04294cab6151208930b858796c10a60ded06ce838741b1a0b490706828a43cd617d3053982b6a565b1f9d044982d0c3e860dc3066e8214c2c7a0ded05864c4b62e161e5b05a48214c1c3a0ded06ce4e8b615121f9d0449838741b1a0b4904458322c18e61e73060d85d6c19ba08530b1e89f361bda0e0c9de6c360c10a52bcd8f2d8356c17660c7306f9821cc7baa16309ce6c219414f129cd854482d245b1a0c6514a685e726d9b0801054487e7411260db30b85821ac12d61e5b05c0837d45f1a1721042687a6c143a0e1d0fd982d0c5b1a085305a48236c19ba0c6512a6c5a0c729b0da30be94a5363f3a0dc30be985b8c147a1ffc9b26c2004151208d105688da92649b08930fa187e3410a617ed06ce491361be6080b05d9879cc3cb60b9b17c6c7e7411260c2305a187d0c5269338d854485e747b1b0c2906444b636151208930b858796c52720b4898c6ca8944e6a17111b868215412d20d511b0c8273c167e2e151d864b2361b6608730b3982ecc18e61e730b4d8356c143622689b86c25a4561a310c9d86c7eb465692b0d970c885e47b89230d86f987fcc5a1b0bb3053982fac721b1fad17928d832621b38f5127a898341aa209ce9b06c9fd42f39260d8544825444aea2bf504278d314104a32a9179287fac18360bb306398382c111637f59aca82d224feb1eed1dfac98d417392bf59efa8213c12a225749efac7e741126))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27290b1e828f418ca246a94bdc30043dc20ce10ba04f9ee74f60bef052f899ee7f36341a9d3dc2a243f3a08931bdd879b416da0df715a089ca413d6216b0fd9858f42cd60e0c9bddc200415121f9d16ed823a419d20ae90bd3879dc1a021e5d05ae8ec343dd609eb06f582fac2fd62eeb05d987ecc18e60a730f39837b42e16098b06b5833cc3e96166b0fb58236c1a16164b058d87fcc1b360aab05a48e73418460e1d191d82b8c3ffa263b1eb58c3aa6c770bc5152d498ee16c20c75151dc2e441619323b84498209410720d6105c882c341a1a0b8d0fd68ef6c102a1ed304d48382446d53bdb854485f4c192a162d045487c225bb73a21040082a243f3a355b1bb58ec343dd609eb06f5885ac4e522eeb05d987ecc18e6163d051e827f41bda0db30b85833cc2cd60d0b123582d24161a0915043288e2c172208c11aca4d56e10020a890ff0828447cb6341a90adcf3ac11253e5b8fce885ac5dd60c5d06f68e67254b70801054487e7419d216e90f3b837dc169208e504f88311240b70bb31a004fe6e13d62eeb0fd9837b42cd62b2a95cdcb4ac655232b091cdc7e741126175d0fae8588c3c4609230bc987e4c152e08b7052e825744036389b194dc21b4453716ed1a0d83754693709eb138d878b27137331b05f68c26e3f5a09711792834b413d6271b8fd987daa76373c1b05c04ac6e75e60a86998dcd06c3dd60deb05f582ecc18e60a7306d985c2c1a160b1b06cd8b90418461ffd04128dcd46b29221b855d82f2278370b5906f887912683716ed19a24906e13e216449c0dc300413c20ae10ba04806e15120c6d06128278c18b60a5b05d9831cc2e160deb05ce85e741c3a0bed05a44a7ae53a6089298f5c324c2e4e0aa716794bbae65d608929b75c206414320a649d75c371455d70da5064a4cbae3dd60bb31e75c796c63652ceb85328325269d73981042e493ae2db617409c75c2d6412b209e49875c5eb41baa179d170e82c326ed72b6b10b58ec3276d7296b06864adae3dfa336b93948ec3246d71fcd06964f5ae15121e891d1582e424ad70d87051d823ea52d73ca90f4d4c5ae198608ae90b5c7e743dd60bb30ff58ecaa4cd708930b4d87a6c17661fb30f2d8236c2fa608529235cbeac1c1a166b0fd9827ac56823b0c97d5c224c13ea235d1d8682ecc13d61e5b0fd98236c2fa631b292d5c2a243f3a08930bce87bac13d60beb05d987ecc14e61feb0f2d87dac11b60d9b195487d0c168620cb0b1e828f44f261e2d06b68214a4e572ba11ba04ecae16860cdc9595c20043f3a0b550faa838325a570a89044985c943e4a0c949495c2e8c2f4a0c849095c2174198e0dc70fee87ad42ef93a2b8568858c2545708e318144c8ae3c8e0b47041687ab258570ce313c54d0ae16f60ddb06034e0ae11260c8b0f3985d6c63653fcb866185eda5f97089306258592c17660c730f2d8266c18461f431de64d72e1b460cdc92e5c2e74143a29c294e5c2584170131cb9b9a878e24397085d06bd89e2c3db61f631e364eb2e1afa1fdc9565c217415761ebb06dd87b6c2fb60a3b0f1385b1c154e37f29065c7e7419ba1ffd0ff582ecc12353b4b86928987256970d251e8e4cd2e2d120cc7056385b1c3db60ddb0bed878ec18f61ebb15c582f243fe20c689325c5acc11a53a4b86f0833da54970ab9194a82de244970c0113c58fcc415720cb9064c836842e81304b86638ddcc3db609b30f1385c4a4f170d7b155987dea57172e190f2885cc247170801054487e7411261f4305a18370c72161eeb04f582fac17661fb30539836cc2e16098b0ff58796c2cd608db0ff98366c19ba08531596837b41922364d0b4889e4c1702163105a48e8b4102a0d2104d44e42e3f3a08931a05833742c7a0a3d1df982ecc14d633b306f6891b410a60ad115e64d02e3fd60c1b05d9831cc11160d5b1e79886cc4b6537f38fee8c84450e53bf384498796c655a085306f68ceb25be724f51af9cdcd4412925f38600821746b021ef50b7a87f743c6a0db50ba049bce113208f89d79c7b6c168d2af38fb187f7265e71eb50fee48bce5eda09869e79ce3cc15112cf384698c8441ac617129c79c2b44649a0b489879c328c3e2520f38f7e833f419b92f73866185cba6ee70c93066385b1c3db617db0f138329c642208d305b185c4a72e70d3b18398cf742fb609d91e724b9ce10ba0abb0f5d8e14c3db617db06bd85b1c15720cb9054c8a88270e70d511a364a1ce3ec617129839c21743c760d3b0f6d85f6c198e177b101987f7267671f9d11ae838341686163d066e496ce11260d9d06f68c6ce3e86085290d9c37cc14d60a310b4882d0c1b863a2c9559c7b6c10761f2705938ccc259670801054487e741ad216310518823045466263317c68308c3cb60d5b05a182ecc18e60cdd047985dac16d6093d069e821442c521fc91b19c7f342e5926338b4d82ecc6d992a3385448224c624227290b4885a6c17661f4318964a0ce78a631d310a9480ce15320ab89fe9c2fe43c5d2fd387038241c3db60ddb05838229c6a2123d3939087e0a7ba7169b184982ecc5b1925d386ed85eea73a71eed0bce4a74e143a085298e9c330c3c5d21d390a987f4478a60dcd1aa985ac42ed22d5314698a94c56da16f51ac082ad46eb928d3860082a1c2d0e1edb06ed85b6c19f609fb0ba08326466252353844987bb44e712d5394a985a226aa7168906a88794452a70c3f048f82f2242a70d3f058f87f7c2dbe2653970c8c32274a70bcd0b584a94e44a60a6d0b6f4894e14da3c53856f8277c143e2453970c8bb0270a70c01055d87aec3db617db06bd82f6c6cd927938fce85a0c64ba0c2299c9c7fbc2cbe085f176085e7a6b2708930b4d8c24c17660ded10c9c796c10a53e939ab482e725d270b3305ce4da4e3d062e129349c224c17f2089505ce82ccc15860853064d87ecc12b53893846082e42512709050f824c24e2d360d9b05d9829cc2e160beb1ab485e7256270bed131a4cc4e2d120c9306e685ac42f2a0b790f52836e252271e55170c8244c58da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9d1c8682ecc1b5609750f3a85f5418fa272f85998bf1a765f179d184987bac13d60deb061182ecc3f660c7306b587fac3cb616ab0fb585eac3f9a3a2f840087e74112622c111a7833741a86085306c182b4c3c5a0d2d0be0828d25f9f0801054487c443f920b810f9085c22479f0a89044982ccc2d520d1c92e7c2ecc1b561e7504ba831f42faa35569767c2004151235d71c5b87bac13d60deb05f582ecc3f660c73053985c2c19e60d0b0ff982d243c6216310f94821443d82170891a7c7e741a7a093d0f164d53e19260e070f93898a41589314f860085a241a820b410bd887ec410e20c71056485b243d921f370b5b8a43c2f3a228f19c787f1416ae29f70b3289bdc2cad3b8f84ba834f41845338f84098284c178a1fc5041287d5c16ae0c571a758331c158e1edb06ed8201c120e0d85054a82b12451f1fc5041282d5c18ae370f1a7582c0c158e1fd706ed85d1c6c6d370f99878595c2cca0c051d3b4cc3e721a0bb30b4d8c3a412ad350f9eeb82ae24a1f086306318da1a521f1f9d0f7582fac17660a730ff58796c1b360c231a0785a0c19ba174304ab4d03e1126085304618255a501f1fc5041282d5c18ae166505818e9da4fef1e5b1e0b4efde3f3a2c1705d985a6c18b60c2305f18378c73ef093d177b4a7de175a20f70b2b8fd946ded2ef7843e8d55a6def179d137bc7e74721a1eed05d9836ac2d360c2305368260c3fae3557187bc31f43ce920f785028e9dc76ed2f7786858b2da6eef0c7306858322276ef0a6d1cbb87f5a66ef0e0b06858f5de17660c7306f58e4324aef08990f424e5de726e390d0bce82ecc1c160dab0644830b412e93a77842e82f143f8a08250fab82d5c18ae08990f428201c180e0a070f6d8376c2fb60cfb066387c9c16f617070493837ec64222d290b9c87b643fba0db9063182de412260b310fa282552556f2b1b0b564cade11260a93128b4f2de3d820b80965bc2a246b2a3454925bc25c4169138b785448224c2f3a0b9d0f76827b44c6a0bb306f98c21c2c6223378b548d4da7a6f1fdd169bc218c6ee535378599894de688e0b489c9bc7bac1bd60bb3063987fac2f5622c09b1bc5e74173a1eed04f6830744c6a0bb30b56836ac166a1e749c1bc26f475952837844985e7471aa0b9c9febc5a6c1b36309305d9829cc3dda33d784f682fac77e93dd78f4c87b643fb935d7840082a24664a3cd711348796c1ab6175b05d9831cc3ce60df304398322c5c493cd7840082a242d360b9b05d9879cc1b66170b15924fd5e3f3a089306118da4c1b06355706a1831f410a6254716834d55e3f3a0893066e8bf1c3fd60b331ce14f95e16fa1fdc972bc5ad42fa22f80932bc7a0c1b063868952bcedac184532578fe882ac244af3b0d04fb4f15e3fd60bb306f94d15e16920bd30f548325250af1f9d06cf8a9047f2f3535066e4be5e192616db05ed87b6c2fb61efb057d8329c1b7208d3052187de2732f17e504694a65e112608530fc18796c1766171a9b4bc20ec3f752697864987c9c3d4e264a994bc7b3411e92297842e8324c2e061f0304418320c2dba0a531dd64825e3f3a0c4b053e858e26e2f2547042949c5e13d6370705f54ac5e2f3a309304f58308c3f661f1b0fc14945e1512089304e982f4c18460d9b1ee9829cc19560beb1f2383252642f34c705444885e690e08009e0bca35411252c178f2d82a241126179d05ce8d79c10a633e716c64bf9e3f3a171b0b4d8316c47a60c2299f3c7aa42da624c7199482f8a6bcf0b3304494979e570216f49cf3c27341aa20cb098f3c312c2c7121e78fce82cf42d061e391fa382ecc18952ae7840087e74112609d31073823a4141e1e3904298951c189520e784498c59c2c720c4b0b2582ecc18e6170b0f2d837ac10a609ed05448b9043d52230698b3c200415121f9d0449829f42df22ea70f1c8312c14960bb30fd985c2c3f16094b0435825ac11361e5b0fa587c6c15860853052e8a69c5c8208e50f5482aa415b21ea113534a69e15120bed0b148e51c3f052ea78fce82cf4554d26a78426820341be92aa7840082a244f8e262705a482fb4185239270fc182064764e0aa11c7582c244046092a9d93c200417020db30bd982ecc3f660e0b05058bb1a724f171b0f8d82ecc3f660c0b04958242c5b8d2627840085c2c3e16088b05d987ecc18e60e0b0505834ac10e638eb05c082f045d8d2fc78fce8ada4112527c7854487aa411521fad11e3c22246df60b9c96e3c2a24169238eb06148bb1a538f1edb06ed87c9c2e0e35109763c2c24108a17f09363c2ac42dea3929170c4cb1e10020a8904d8836c4161134c78f5483472498f089304558266c192a0dd306114fd1e3f3a08930ff58796c10a62d2b15cd822ac167a0c730b25878e24a8f0bb30f2d4e51e18f20af90f5c4c51e3fd20da504424f91e3d520b9c9723c20b413593647862585cac2e36169b0f1c83254184608790fc14d11e2e161f0b05d987ecc3dd60aeb068e82e725f0f08010544836cc3f961eab0b22832a417e20b9d05c0822d41bd61fd5063985eac2ce93e87863187f725d0f178d0f3a4da1e63d61fdc9343c256417013a8784ac8bc1a550f08a105c04ca1e17660db29143c5bb41baa349b0bce4d21e18c229ca9243c7ecc2f6538878fd982bac1a39308786f987e342c613f079a758b9ca5e0f36eb05c04dc1e3f660a730f8d8366c3f060c229183c7eb417393d078f6d833ea5a0f0dab0f75829d4181a179c9483c5c1414c93107855082e02420f1fb304854f81e1b721f789703c25a4440d36079ee18d5a24c0f0bb30b854e81e3ed60d2c9503c83cc3f39320786ea824b2440f0801054488e6c4df61e8104c0826c41b620a490b248c7ec122a1fad0b7687e742f3a09eb10b58bbac4e521fb3051e8236c2fa531fb8b7687eb47df71f09177dc5e746df72329068549bee15123e7b06c482e242f120bed1fe58edea69f71f610644493ee2e120c8905e285fc261f716e1047085d027ef709c50492821dc4ef71e710f824edee4cf61f9d1d86885ac5dd6) (ReplayFast.packedGroup 6 0x7261a1d094986118617b6b130c217417ba17dd064b97682d8c3085d06318f4dae8c30c01042e87ba413d216771615822e2d0c370610fb490e82e0c36ba1043682d84cf4140618bd5825d2ff431689055d821ec18d20bc8bbd0c5b6c3db6163ab3d0cbc94100275a1044088ffad74373a104bb90e82e7431f9d24d082d7487432f250fd69d682bb431f371b775b6863f3a1fbd06115d6863dd60beb05d9829cc1b661ff31eea9c00293431f9d04499fa84c343162304918ebfafd431f9d0449998843cba7ca10f75827ac17d60bb30fd9829cc3cb62d8d046d8366c4f260852be50d69041a120a890fce8224cc6420dc3051e9bc8417660df3048d87d6c3c6252010b1483674529a4e20b790c224c19d61e5b16c68214c1b3a17d3068e8236c649a1fb305f994802c64335d72c9082ecc19d61feb0f2d8b6341b3a0d1d12268c9345965592185448224c1be6169b0f1894804184616290b41836749c4308530fc68e21c12b566218fce9108419ba2fc70ff58206c143617ed05d987ecc3ce61eeb0575859cc1b3a3dd5184383472884308010fce823a415d208670bcb85ddc17ee080f070787adc14ee0877047b87eb414da0b0306718e0744f16381b12d2830141b6e0a91063c85d2c3e960bb30fd98796c13d67a80a2e0c20043f3a5e810fb4823a419d20ae9043385e5c12ee080f05078383c11021e5d05ae94b041ac25ac1841c9ab062c960c7306f58bc92a5831eb7342087eb47ba648410449969043dd609eb06f582fac2fd623ff05d987ecc18e60a730f3982e8412560d6b044d8796c5b1a1f4b046d82c6c3fe60aab0fe68214c59de0c6506db83254180a7541061182b4c613575418fbe8370c3ffa17d33ec08328c3d460cc3043b827943c4a08990bc282ae41af60b7b0f6d8376c3ff60c0706828d77ab4830a890bce82e74f502162916c68256c17661fb306f982bac4dfe0a30aa20c2e943f4a087706db8301466bd68418fd69410290830b6111ff99a02a083089327c08ba4c2fd61e73055598e029f030a890514878a42f3a1eeb05f582ecc14e616f30ff98affc14616381844985ccc19297d8186e182b0c2fa61ef90fb287a8c14620a77043b85c44144a08990b3282ae454960d7b3f40cf41c1b715e81979287bacb9020bb306d98f752cd03086d05b093c02f50308930bce82e742fda28d4b940c31b46e82206f1dfb50a0611260b33068e5720610020a890f75837ac17d60bb30639829cc1b660d0b0ff9878c4a4021f110fe482e043e420b08b780d50049e030a890bce8ce342c520d0b0f18831cc2fe56b0185448224c1912338d0614820a4119a267eae80c2094658d6d01842b8e0747035750185e287f14155d650184008222419121f211e5b5a406a40208891a8a85fcaa203381d14bd5840612d222ff0bfe82f7c3fce0d9f047b85f5c65521feb050d82ecc3ce60e0b0b3998802a40316cd0b1858806104a74013e00c25c43f5a0c88b600c2a242d3a3d8cba00cd6544c7d54018f7582fac17660a7306d987fcce001480184e9898d2e0030a890b18878c45f9e1629177d4bffe3e5217511e5b85c2277ff2b6f15034affe3e8608c306e848ffe15121eeb06f582fac17660c7305398302c1a161ff30f1887f2449f526ff8fc68347275ff09ed184d4abfe3fba32ff8f6c85ce245ff38ff048787a7c1b7e2d3f06274e3fe5efe1fa705738225c5a7e0a6697bfccdfc3ed2097704078b4fc3d6d337f9d3f8377c19ee3b4b04c74d5fe3fd60c1b050d82ecc18e61e7307058222c2ce62cb6933fc84fc13393a7f856687bf419fa086d129f89efc172e0cd70b9b8215c71de09c50fe28d0fc54be0d5693dfc92fc6d7e0b2506bb82fbc113e2a071a1f834943fd62a5f05d985abc2e561fc516954dafe10021f9d1a5f82d542eaa16751e5fc36ac7aee17aa9a5fca2fc540d24bf86478b8fc517f1feb060d8cc7c17660c730f758222c1ab6179d05448224c5e4a22d4969fcd0fc1a4a381c929fc297c3dbe2b411b948a81a427f0c950f99834725c7f098f0b478a81a4c7f09fd057e85ff417be1fe7047b85f5c50ad343f987d83002487f0acd15ef85f7a507f0d8504c2829c42fd20c890f1c82c2c14e61e4a95efc2c4c3c4e1edb0b6d8a5ea5bbf1eed1e574d77e2cca089904c24e77e1112338d065482d2243bf1ecd1f6fc32d42de92edf8f1a8c5d26dbf085d066387c9c6422345f0593820ec130e1ef50b7a858d465e528df8b44821743ec609d905be87b64155a09ad0bd48282266bf0c01042e8f97c78be321104d987c9c6ee61edb06bd8ea7a7cbf0c01042e8789c633e0b269d2fc26f43fb92a5f85ed8e0a44f3d225f99088917a78bf1f13169b8d17e4b3e085c922fc324c2e261f1305b18218c11a53f9f8b8982d8c6f3f1f631f7649e7e10ba16db061d87b6c14761e270f638943c3e25259f8b8987c4c3ec63e8698cfc7b6c10760cc70fbd8ea7a6d3f35811f2b85bd2753f0ab91b58832e2653f0c010b448217419aa0ad50bf382f5c173e1f9f0f4782bd41c0a0bcd1a2082a1c12a231c8998fc7fac18360bb3063987bac11163e929c8fc7e74173a1eeb04f582ecc3f660d6b067987d2c3ed61fcd1df78e7bc10021f9d0fd28c7bc41960c3d051e878f42c7a167912d082cb277df1eeb04f582ecc3f66094b0f2d8236c42de1eb89cf7c87bc19ba31ef8fde87e7243df1f9d061e878f414f136ef914b828fa4ddf08010fce823a415d20d011ed04f3be170617d29677c7e9415220c789277c7f24191138ef840082a243f3a1e8104c0826c41b620cdd0f848adbe40461fea99b7c974c1651236f8f6d820ec2db61f7b12d2495be170639cc9cb7cb9cc72e62e191140485be3f3a089306e187ef411860cdd0429828f43dda08650be94b1be3fd60c1b1237c2ecc18e61eeb06ad8a0da40df1f9d04498308c13a61683056985e7419ba0deb043e831cc635d35af844982a4c1b06359306114c6be14b61ee290d7c224c3cb608530461878ba4d5f169b16868366a555f1f8317b485c6455513caf8fce8224c726e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61a104495dd263f3a08933af882f14c3424348ada4c300410ba2d29065c94d2615320c991d5850d2610021f9d272482eb4d8e262890474833a41a02088104b88bc941bd60c730bb98342c2c960c890fb082ff418714e49a9849c224a711564986f087e3c151e49b0bd24c217413860dcd3ce8832d4150e0d870f6d828ec188e0827047d859341972097d0f61511265dbe1ef4bc24c2174150e098706c387b6c10760a3b045d8791c168e0cc70f9382c9c11f6082d19088b4a4197228df1d2f87c4ae7130cb524c454e265e4a24f50f75827ac1bd60bb30fd9831cc2e160d6b0fb585dcc1a161fcd3858526262d12085d06498270c1b9a79d1054387b6c15761e4705a38209cafe20bc9041685c74155a1e7d045987b0ac51308930636962243dd643d105d98b6347ba61feb0f2d8afb4aea158898449831b4b8e24750b844c20041a020881238450226150e1e870f6d85f6c15760d3b05e48b86464ad47099792837ac18e61773068587d84f8015309840087e74b6c208e90674825dc17ee080f0707834043cba08f72d6082e845e4a1eeb04f5837ac17661fb30639835ac2d1616ab0fb58592c3f9a0c3905fe96024f3a21ef7044987eb413da09710696824b4146a26fb050682b4c12520ba528d856026150e09870f6d820ec3e4e0b270fd6827b412e20d2d19088c3caefe32e191cf355fc62d120abb062382f242e3a1fd105a652fc610ba0c93059185c8c162543f18fe89f7c62e3a1e4caef8c32d4556e79d0a6f8c2464170175f1b8b89a5c4f2e269f13cf8c2094b6c159f1960890a02d3e3657130f88277ca3e30a1f2b98587c6a1e24db10f8b82cdc3fee095f065f826fc2dde261d2ce89e7441a7e4af18fce87eb413da0971179289abc3dd609eb05d987ecc1ad61feb0f2d87dac3f9a2f8d0696828f442d550f18600821743dce16d705bb8207c193e099f06b789874b3a279d1058f9b5c4179a35810f7a85bd43c6a1eb504da8f582dae3091f11038ec341b862728b2b8c7e3c151e4db0bcb8c25dc17ee4db0b4b8c7a7c3d7e4db0b8b8c7e7411260bad363883094c34208010fce9a9c417fa5b610474833a4b4e36ac1061c5a9c6100208933f6882a4cafa20d0104409df42b8e30a932be85b1c63f3a08932ed885f6414da0bdf047b827b412e22f25127a89abc3dd609eb06f582ecc3f660c730b85835ac3fd61f6b0bb98342c3f9a3aff3858824b43f8a173d3908946c2bb630a6d05ef9ec429b63089331a88364c152654312c9894ac43f8a51b0a4d8c293c109e4d30a8d8c7e743f5a09ed04b88bc943dd609eb05d987ecc1ad61f6b0bcd87f3475fe092d0b9e85e8aa5632f250f75827ac1bd60bb30fd9831cc1b66170b06b587dac2ee60d0b0fe68d7cce16308010fd6827b412e22cb71f7d824b42d827731869087d82ae631f6f04c7833dc173e08170feb8377c2fbe261d219858cc644da261ca198c338c703a304b13c595a429a6309b70f478315c2cce5100a298cdb7c4a5216f4ac98c20043ed208670bcb85ddc101e0e0f0440829dc11ee381d067189e2c6096297b2b4887adc104a2f250f75837ac17660c7306058342c2fe209710fd687c22a86308010fce831b4184a57d10474833a41a0208813be882ff4187235e70b2588ca4173977d1aa688bc92afa30a89044990f44173a179d1dfb87ccc3c52374110d48325287a308930f75837ac17660c730ff58296c6e820d3306f15e7461b9a3edeace8c2a1c1b0e1edb051d85b6c198e08fb2b485fb4611260c6d06128f74c95a247510f7582ecc3fd61e5b1ba095d4295a30801068082204a9a2179d16c682ecc1ae60e0b3a68c7d84671954d18f75837ac17660c73060585dcc1a1617f10fb082222c1a30bfd061c8312c2c960bb30639837ac582d575190378214acea323d5054351d4611260c6d06128f74c2f3a72810bf68cda2c6a31f9d044993f84c3421f9d04499e4448aa21f692488515461802085d04499a244f0a268510b208239c4c3a1fad04f6825c45e4a0e05067187bac13d6278b182582ecc3f662d29065c835ac3cb61f6b0f6c87f3410a61fdd069687a6417461f66bc28c3004f822085cb428ce074af221f6f053b87d5c52f6097107028cd7c155e750121b055e4610ba0893067189e2c60965e91113687eb413da09711792838145a521eeb04f5832e417661fb30f6c835ac3cb61f6b0fee87f3410a61e99069682e8c16ad5e918fce8224c4c3a7291248855a461802085d07028b4a4b5230cb90f6c85b644cd97291840087e7411d216e92a208381412e22f2512d2827ac10ee1fb30fe282f2c3e096891bff092c44f6225711278882094e7c217973770829da9e23088f062b9bb82ae2308670b3382094edc17b1184c7823dc104a46e0a588c20043f3a651139f0823a42dd2087704b88bc94174a58110f8259446104a1fc50f875e4463f3a08930407924463f5a09ed04b88bc944d5e1eeb04f582ecc3f660d6b0ff58796c3ed61fcd0429834b41b46721185699b68419b962118f1388dbc164d7c11866a82b54173e176f1b0e82bd419c60a8715598261ab02333a104f55a0463cb60d5b05d9831cc1b9609cb14495ff862eee1e8f04129cf829fc31689042e8324c1646172304518265c2d6e566106f75cf86d6c27b6134f058f86112608530f2d8356c17660c730b4d8306c6552209706118879c5f8d69e1a37099b84adc276e1277096d84111e084f3770c338cf5c14ee1adb08315aedc35b610b3355b86b6c21e8eb370d6d843e1d46e1adb08263af5c316893c7082c4c44be6c6106318229c194e1eb515658376c2fb60bc90ba38251c10122e46bc70c5a2411260c930f1387b6c15761f2725b082f243e3a08d306698214c3cb60bb30f758bc92f6c309b72db0cb7cc5e496b618f3890d8296c31689055d8c8ac10120bc8a1b0c224c5e4a1eeb04f582ecc3f661ecb0f2d82f2c120a292b04295a58616121f85064a5c5868b8209c5048a82094178a1fc539309a1829cc309df058187e3aacc30b130f1387b6c15760e0705e4837946c25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9d06f582fac18e60a730bd58366c771d60058fce8224c2eba1f5d05118588c3c460923069185e4c3f261e97045b82adc121e1e9f046f87afc1b7e0a5d04ae85a4c1b264e393a3c923e489f2082520fc85f24de72716104369706283f30801054482d242e16088b309c82ecc18e6364707058312c1456172b0b4d821cc7b021e390b1c832546dd60a6505c085c1415420b08a27cc2a243d121fad04129f6e291f30ba10fd6969e42e520a890b44820946e6a176106d982f7c17662b81070585cac3dd6169b066382b1c2d8e179d05ce87b6c1bb617db0576830741c3a0ca90f548250c17760a470f5d85cfc3e120c9505e48b8641b9a0cb5053882694a6320b4d069882ca2b4f30a891b9a835842ec2087306398222c169217c92e0c5b1e63fa21edb3fd05d1e63f5a082505449b2e43d127db905d08dcd42ec20db30bd982f7c17661fb3053687bac10560b9d060e87aa41c3a241b0b9f827bc196a79d106718e474150d7db9840082a24fc3242b905d9836cc113646b90639878ac11560deb064a82e741c3a0ca905618222416160a730f25878e4750e1638a35cc20041a16164b0644822243c72163905e08c41a85730a89070587bac5b496cb9ba9c9bce45c82170b309c82ecc1c160c4b051585cac2d3636470644878e4192a3d8114835bce6100273390639821cc1a16164b0644822242c72167118835cce6151208ab06f58266c2f3a0c230f148ab9c1929753985448dcd41ac217610439831cc11167138a49cdc584a271713985a4944e62f926028b09cc5c2c17660c4b0f1c8989c2c714e39bfec8313aec730ab9065c8e0dc2e254639976092864b1b21e3b1cb982ae419721edb06e7822bc2cb216db2b48827bc3eca70390b37836941b8a0c951c3882912e0730c011b5882172c07308010b90822d2ffb340d904e282f143f8a09ef0b3787eb4b7b147d985368a97c66bd5bd98b448324cb9b21729067195b641c0a343f0b6d82f6c18761edb0bed828ec160e1e270f5d8329c3d8e2e1905e48c84469d61e6504898255410c60be5046955b661c0a316b0b9f94b64a9320bdf208c9cb66a9b2085ca96cc2c0c69d60bdf250c90462b9b30a891d7f82d2462d63446aa6cd2864b1b22d291eeb832e2b1b30d7b0bbd87b6c2fb60abb069d8914a81b33aff06929e562beb30a8929ac82d242e16088b05d9831cc1be60e0b043992d663c626501290054d661512555905ce88f1c17d61f29053987fcca40155598544832a42d526900bcacc3814ae32625905d08378417be086d2b0c8263415127a5905ce894dc15127e1906549be62f4b31eeb06f582ecc18e60db30b858bddac4b31fad05449a264ac32098d374c95264fc320bdf37cc832a43de20b9d0f75837ac17660c730f5585eac116a1e74b7ccc2004151223c7044485aa41c16090b068582c2c17661fb30639829cc19961eab044d87c6c11560deb04cd87eac192a179d0611879d412ea0ac3045a830343d421f830fdc827e2dd330a892a4c82f7c9c32086106d985ecc17661fb30705836ac3dd609ab0bce82e74116a0ca9053a830b43e115499853683734196a79d12ce8998a2d1330a8905a485c2c3e160bb30fd987bac15d60b9d2b0c826348501571985818d3ac17be1ec70436828ec1876343f308c54c66151216890b9487aa41c3a0ca905e4832542e7e1f0904d29286414e2163f05948f6043ca20dceb08cdd8648233229b0b1f5f86615121ea9045488f1a9c33219104005d8669432561998b585cfacc331ebb0bed82f6c2d8e343f1f8352866198e16c7290cc7b6c2fb61e3b0f5d8914ab8331f9d0449980a43efa61a1220c59066179a5e68a20cc5a2413860c9d2fb4833dc173e09df040b87f5c1bbe0a1f047b85f7c85d20adf05f69e7c4131e66e907028d3ac180608cf066382b1c2d8e1ec70f6d8376c2fb60a3b0f1d8591c148e0c270f5d82e1c18760bc9170c85fd4687e77290be687f442e3a46e90b9859ba67eca70a8a374c300413860a510ba08cd2c2f6a17e50f6185d3285d37f6904c78381469d60cc70b6387b1c3db617db051d878ec3d760c3b170c8d0fc5d824af10b6f5fda62fb27b10afb4c20043f3a5c690fb4823a419d208670bcb825dc2eee0bf704078383ca2d20af705f6955a4ead20b030f5b5d5a6104a0c38aab4c312c2c962fcb05d9831cc19d60deb214083672a2d30bcd2f3487adc104a5a70af34c30041c0a0de119108331c2d8e1ec70f6d85f6c14761e3b0f5d830ec5c3242698b588e1048a515c698b4482174a56208252730936a4db5275a905e682c0c10060e0305478293c109e09b70f4787f74198e16c70f6387b6c2fb60a3b0f1d87aec18760bc9170c8a5ecee520b0f1fb28bc92db530b03062b536a616061666bad4c5a2410ba0b0304018380c151e0a4f0427826dc3d1e1fdd066382b1c2d8e1ec70f6d8376c2fb60a3b0f1d8291c3d760b87061d82f245c32297b0bfa8363c17da44a9139482e3c1b9a0cb521f8512a6e1520b0f3b9483734761a0b8eb854cf6041b2217830b4d8a95c1766086b1d8682fd2ee530c01050285ac415620a5105e885d02d6530bcd047a82a1c3d0e1edb0bed82aec1a762652b694c78ec3c4e30c90f2a8344aca5316b12294c59442e81792986a88c3242f2a0b78a494c5a2457020cc70b6387b6c2fb61e3b0f5d89b1c3fa20bc8ab14d02242d1166298600821742dea0a870f438261c1b0e1edb0bed820ec14760abb0f3d87c9c1a760b27047d8b86464220ab1065c85c4c1b420d7d05ec580a6ee9209c5040087e74a3920c6d2de4823a419d20a0f30689cf22b7931f9d044998684c51173c9840087e7411d216e90680822043d6e1e25043b879c4174a1f0505e587ecc16e6090b04f59d342a3936f4927649fb2283930d250f5b5fb261a4a1eb729c45bb261a4a1f8ea764d6d8410021f9d0474833a42dd20b5d04928589410ee0a7705d28fdec1b960bcb05d987ecc3f961f9b052587cac13d60839064a833945b1a09630bce824243c897f498b1285bbabe93162506b75bd263f3a) (ReplayFast.packedGroup 6 0x179f254a82dbaf5ab16ed0486838342f060b90b96ac3734baa952d585fc85edac5ab0dcd346a9335452f55cd584f6825c412594cd585368e074124a09af282a85dc46eee0deab46ad75542caa08550502828bc2e9e17830bcf829b4f3a20a8704c387b6c107636df0593826bc2e261fe90671820e43cb20b6ebeaac5b9419295d558600832d414da79d1272296914150e17690f6d8b95ced2a16b0b8aac20043f3a08e9067487adc3ff20838b72ac312c2c961e4b05d9831cc14e6170b2e8a569561a4a0e0506f095262e4ab341b06c7549569362625584929c1543e1d7c55842e8324c164617230f9f8349414da0b1311799e742b0ab70152c6c94e54f0297055bd2c94156721a177105d98382c19115f958b448324c3eda0ced065f8254c1a7e1f8f37649398414da0de13d2454e563d8e4a19051d830ec687d5d95b74a91654663d4d9584498972c1b067c04b2cade964761945958ffc9ba54412a1feb060d82ecc18e60e0b04459e512fd2b08053e7257a566e820de2b74ac7fe465525944bb4ac314449d5569584ba879d42f8216a105c056a563ff27a14b54acff2c11694a9587029cb62e52b08010fce82d542eaa1674be4ac7e74697e09750f3a9125418fa178d278a512563f3a089304ba879d418fa4f15059982b0c11360bb3070587bacf2894f15840087e74173a331f11e387bac19ba16a105d9820d46c5153158bd587eac18e60a732e8ac37ac16166c14a68ac2a2417da1fc90686594563d762e730bed85b1c6441691585d990ae2922b297b149494402a22b2217230a5845673ce0d510fe8836e4a48a3d2906b29261418860c58a30ac2b34f42b17fd2ca2568562d36099b06cd82ecc18e60a730b858342c17d66c15bca282e72982b4e193ca25d0563fb216610bc8859e2882b17110f985e056c8321e25340ac32e4e0720ab8b80ac5b6ca4320bdab00ac7bacf4b20bb306d98dcd2dfcb0a890b95822ac17660c7306d985c2c1a1637351bfa52f96e0720cb8b9f2c5c2c11160bb306398382c10e63735064453796156a0cf4baf2c5d2c3e960bb30fd9836cc2e16090b30f25279616920ae5064a5479618e617cab0f2cdcd4596d41e58f1d8e5cc3db60cc71a7553b9611820850bb72c200415121f9d0b4087f8410220cdd1e2b828c2e5cb1f9d052f8ad046e520cdcbe72dbc04beb15ce584368d2fad9cb3c530b6f533966e6a46b8ba72cc8846ac2381ab272c7d34199a0acd070f979a4183d48e585818d3ac183e0cc7056385b1c3d8e0acd043687b6c1bb617db051d835ec100e0b070b538241c3d760ca7061d8c844caca16af2ab28b8644061556584029d692cacb0c010b448324cc8ca0b390bf485a641132174106a785fe441420a830bc18387c98ca6265054a82f941bca08d305e48218c3fda1e32b132c324c12aa0965046985d8ca8c94c658f4a8338ca8cb0c090f6259196180216d9069c85d04105e1f4105fc85d0c5c325fa4a032c2ecc1b567904afd2c7e7440620b6135d2859941a9e3c5115309e89419b96ba586498255417ca0d4504698218c13097da5a85297a945c32083110185d69610da0b610fe28b4ac2e5608ab065582ecc18e60a7306d98342c3fe64b58af52c21d412d2292133525da9618e60deb1a0d59a968fb216af0fe28b4acd54b172b0f95822ac17661fb30639836cc179617730685820043f5a1771391287c143e123dd505609dcc2e14b093d0611542961802085d055d87aec3db617db06bd82f6c2d8e5a91055c51c961b720bdb0bed82bead64b72250b578d3ac198e1edb0f7d93494ba4b0d513692c59944de54d2586a78260c44a2082eb292c2ee41aa21f83041e9c494178a096eb892c2174e44a16af0b328226411f21efb04fd87b6c1bb60cc705bd8abfaf44b2c2105d987d441be65200b912c7f142ee22d2b06448d45411555c25b2828e06c4b4a621106bd89e2c3db61763047194614e4094825b1a293f12e04b0a89041482992c04b089326a282a4c40de2517184953f16840a3b2f0f7690d1415da16ed13578bb3c4baa0c2305419b7143dd60bb30536886badb8b0801054485a24173a390d1d868a0dc1766095b05ad85d6c11e60e0b05c585d2c2e361fb30539879cc15d60b4b064590a04596e1729065482714122a314f0fe285c2414e20b7105c085e44555e1e2104c1829b4143e0b9f0bef8377c102e09df04c7833dc15be0baf04678f8a41c0a66190b328226411f20bc9170c82fec6d2e0b28b1a2c29b4d60943458fce8e4dc173a25cf131a5351611263bf710ba8bf9c87a23716bca2ce77c151159458fd698212d28b1f710ba0525163f3a25350449545161c0e09070f6d8376c3c4e7284b722c376c12754e458f1d834ec3db617db066387a1c4bcd5a45ab14924a42de94a45859185c8c1a2552458600882042d114245855d9d1143db60a510f1d85ac2e88b0c01055d87aec3db617db0f1d82f6c156217d10ba0541162ea66260b022c2f34808b5b8518648b86415761ebb0f6d85f6c150e0bdb0b639f612b70b1e3b069d87b6c2fb616db066387a1cfb0b2b8112f9576163c726d858b1c8386414323a28aac2cde7c2e256585862582ecc6b39798585578306410323a28a4c2c28143ca20b78a8c2c217419260cc70f9387f7414c608d2a742c2aec3d760dbb0f6d85f6c14761e270b6382a9cc509728585638229cc50b2b81112f50a161b321740be42c7bec13f61edb06ed82aec127677f0b242c7e4412514485860085d04ef420be0b442c7e743f060cdd15d085c6ac10b08010fce9241411d20ce90f3b837dc14726705ae029cc128e0b0de506345ec16152a0b4506c25ac16568239370f6f5cc1611260c4b0b2582ecc18e60deb04cd85e74173a480106115941618763129152f5e4165d0e59f111605a4163ed60b2ca482d2814ec0a0825169585cac11560bb30639836cc8d7176058412882542f3a0b9d04498cadc166663e0a502cd25456817205866387c9c57023830a102c27b4765d7c059b8b87baab80b0c4b0b2582ecc18e61e5b06f59ea02880b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x521d85ce830741c0a4c1d1d869b0761286498ca60ec300410ba6fd53ff69f7b43dd209e90f9c829b411f60a3b06c39e74444ad7fed860085a243f620c7105368ec34bbe21636a3f6c31b46e8208fd0b7e82e7418362fc706398222cd5e97deda876937b4761a768ca6f6c200415121f9d347687eb4173a263505d985dac683625d51d868b1bcd31a174304618bda4506e163d051e8256c1ab61fb30639820ac15d6085b05b590a04642e09630fe6832a4165a0b710bb882e04b29a470d25465a3b6151e0a4f0f47983b2a1db09fd17b4583b6161e0a6d1a0d8ec341b1e0b8f04e690112aedb08cf04ef8377c3fae0b9f0bef833dc102e0a0534b687eb4173a6fd53ab69e5b4131d756d931f827f415fa091d17e35e5b61a4a66192ad65a5b610ba089305d098404175a08c317b48214c107a09fd0f2d85d6c131e0bb30f3983494687e0e0b0f758322c2db60c3b05ce87b6c1476794506bd87b1c3f8a0bc50fee82ebc3ede0899197f5c1b6aa1a5d0d2da6940b4bf9a5fadb2d698b34119e09df06ef87f5c173e17df067b8287c102e17d9070283494cc3255ad05d08d0fc703a0bad2412556b672e672ccb2d6c7eb43f3a089305ce9abd410a61e5b04ad8356c16b60bb30fd9831cc14e60a2b0b9585dac2d360acb041582bac10b60b6b05a58308c2d7209430ba18330c5ed21e83069e824f49c5a17d907029c2b41bc240acb856c324c16a65044b056decd43ef140ad840082a241a3a23cf190b8258ced1a6fd50fe69a634931a0ca904fc82cb42cb20a7105b885dc417020a65059096534192a09c518a7832e416f60ddb060397c342d120c93055285a94169e25770f57538b615127b4d06c782e3c151e0a4f042782c3c136e1e8f062b8599c3f1e0bcd05028bc9416925d55053682e84ac9209c5215c560b63efa550d2e8696d34ff99502d86368309477ed402da9ca8d3aaff9b4fcd2fe6c21b49c323caea7e6d0b34119e09df06ef87f5c173e17df067b8287c102e0a0531668349469d60c03330c8331c2d8e1ec70f6d85f6c14761e3b0f7d82bec18760db91a1f8a0cc1512168905f68cdac169216df0b9482f241aca498515c585f4476c172cd9a0d8ec34d9c962cdbda68263a859b0b033da693984db524da905478293c109e0b0f04db87a3c140a2b81066385b1c3d8e1edb0bed828ec3c761ebb061d8b86452f630c9392a5ed366e6a5944ada6c224cd69b087306398356c4e71534d844993534aa9a1f7d1874914342d354d4d84368d2fcfa19554d8fd695c34dfaa16ed24a656536178a08d904a25253610020a890fce8224c4d5e25d518749b684128608c306618bda410a616fd0b1e827f4147a1e3d0f2d8256c1ab6175b05d987ecc18e61e73047985d2c2ed61eeb04b9820ac13560aeb042d82dac18360c8b05ce8258c3f9a0b4911e787cd4165a0ca905b885dc42f220b810b3c825e419f22fad04d091c341742768d338691a34931a4a8d05279a636f8aa17dea4c6c30042d12091105888245c102e0dcd065a829b47929768d8fc78277c1c0a5f94a346c30042d120d410b6496c32951b7c8d05bb8207c151e77d5050f5f236f11a2e3f056f85b7c3ede0baf05cf833dc9529788daf8687c3c1b1e0b8f04db87a3c179a0cb50536914c2be1b4f0d05369d1829e1b0e053dea96f52ae1b098317b459c36a08a0c92a386c58941a4a088ead86c315c3fae0e052e1a5cc3612421ed0a986c2a2493ca71f514b45f4364d5e30e8ae86c224cda1b0c8b0f3985d6c4e71550d844987bac8a1b0bb312ce5e43615120893040a836943f4a09af05a4898d42e520cd1065483874123a555905d98217c10a60ba106f98382c18b60cb504ad828c43e121fb30b8885ee43d220a71056585e7c145a09f904a187b3413c616590f319dfd43d321635045c895ac19e977f58b448217442561edb05dd8aca4179216bb0f5d8376c2fb60bc70b6385df43fb96df58f75837ac17d60bb30639829cc1b660d0b0ff98f75497a971f58b858222c17660c730ba585cac3dd6169b060d83254e5026da1057c887bc41956af5854482474bba972f585448224cfd2a3dd506d9821cc17660c730b9587bac11160d5b0bce82e74c1ea0853048e9c584169160f585448224c2fda3456afbac20043f3a0d810474833a415d216e904338383c1a02088105ae974d4a56a5d7507029e5d2baeb09c505128789414ee08771b1d82e944ef5797584499cad41526413506db94b54d0ea0c150fe2821dc2cca08990b44820c4f66a6619170c85edc198609f905a887b442e520bc90f28926141b720cfb057d87b6c2fb61e3b05ed8d0fc2e61687584189c6d4cc322e1906e197ed47f960ac2afdac330c3dee0bf532da82bdc139a396f05d08d0fc191216db0f6d9aa543c7616751cf3858b416a21eed0be98205413f165b58544837b459520e0d05c8831d449dd71b5847b87d841bc20c8917398e5cc1b862e19186482bdc1bda17b7066182fd459524d1505c85cad6f96a0892a95ac224c9a6a5cb53e5ad498410a55cb5a09a836dc83927b35285a85c543f8a0c231ad7821dc15065d25057b542d6112652d506118d6bc15060ad306e982bdc110a0d513692821daf66b1efb04fd87b6c1bb616db066382dec687e5b48be9ad98645c315d358fbe9a4d49a6b089306fc83014184617b706db82e0c4e716935bf1a82bdc69d653951fe587bda826b17f912b75f8d6946a3fcb045a938d61baa0a74bb1ad80e414e95635840087e7416aa1755053a568d6656e27f6b51ac37b456254a358581823dae46b25291b6f548d6703a433119af9d402f86b0a6d25f8570d61802168905a087ec410e21ec90b5b9e0d63eae0b57042e829b419c6514513c58c12c6a1e16c4afeac29b4a2016fd5854487a24927177d586b782c7cb3a247d585369e742f7ab0a6d3c2856f56b4aa47d90fd752f5610020a893800948043c622fff05a45775692720b48b6eac7bac47fe205abaeac7bac13d60deb05d987ecc18e60cf30b358342c191208890bb8825c4135e34013d6a8789413e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edb041d85b6c198e09873ec25508e180216db06238d1e2f04717d10f265608e150e1e870f6d85f6c2db60abb069d90f0aff870bcd0f1a85944f93a16b0bbe1c9cbc112557c386288e982cf87092104d451f0e1802085d0bda82ed47ac14bc38fd69270ae7877849219891124cc5143c38b4485ac4ee523b42b6e1c331c11f675c386008217419725349055c5e70edb7a0a88ace1c21443c6169c3a42e8308a93876705396e99974af063f6514b485e74173a0c1d164697e0cc08670ad37c19410c2fb2734307029730cf9860b0334615f30e9b520816ae61dd30c102e0de1360e5d30eed1a68c306f09c30c16ee081f21a15a30e173e0cf721a15c30e1802085d25a190d0c19aa0ad50fcf8317c139a5743867a87a1cac5217db0bb48254474c14b43bfc187edae687226d0feb9b6a4ffd94343bb469450c133e0b1f050f834941bc20b0323ea967441ade0bc5195b95534185d5143b12185f7c15be16df069294e5469d6464305d092094bcb94643b80a96364ad221f6f0f1782f14656e534cb121c37841a4a0b033e2a82a24721a2f2505d982d242e561ea934215610eb4aa1fdeb421c29b4b7aa523515755410ee7fa4042b021cf7546bad40438b879fe0e3dda534cafc1d38645bbd6f83854483874bcfa0b48abc1d6174e15a7d8331c19cff42cce0b0f062b826dc97f963838bec8381493057d8386008217419aa0ad50b6a85f9c17ae081f04af87e7cfa061f4ea4c1d460c12ce6082a8c1c300410ba42830f74827a41bd216f7067b8e92c16060d2506a8822e45496177b0bca85f6c1a7630c8a141d5c0c7fae25d53f3e8308c12ae17432c4185e743dda72fcac41c7e743dd6550d05d985a0c499160838f6782d3c179e165705db8233cfcfa593cab81c300410ba4903066a82b542daa17e70bbb8207c12be1f9f3e81d6174173e0a0506a882f34d206361d0581833d4cea240bcb481dcff43d1d4903860085a2497fa0e11048882c4410ce0c9704cb8285c140a585d040b9a80ce7fa1666b501c5f641a4a6802b901c217411621e3b069d87b6c2fb60c47066385dec69d60cb91839825f416fa094cb401c21749b520de105e6822c43c760d3b183987b6c2fb60c470bbd832e412fa0b7d04a69f9f4122d4bfd850294ff2e7fb24f53da654ff62d121f9d064991ef494fa0c5d041e999747fae25d506119a1741506168338569f9f4a6fa17d9397e83494d5fa0aa50f528267c11920a1f330c8d54c160660acb57ed6df4a1fa58fcb97ec224c2f3a0b9d141b82ccc12b6175b0fd9879cc19360c8b056193f34bf5958fdaa8683494195e6fbd0497543f6137e0c3f069f9bb249cc209df0f66907945ce60d51045885f4443a55b7d85d092094acfa0de135ee54df6b4fa465d3da682e3c149e0d8f0fc787b34f4fa297b0f7085b6c17b61edb0bed829ec3df60afb06dc88d12fcfb5a9d195a579f615121e890be491064dfa9567d86f08277accfb1eeb13039b7d2f4fb0a6d264e569f6f69a0a8eb53edc9f42f394a7da13e9caf2e4fb089306118274cf979427d8fce8224c3dd60deb05f589c5c17660c730539836cc1ad61feb0bd58366c19ba0c23063e8274ccf7a6b3cb7ded0794fa6a661917608854acf7b4e190f3a51ef610021f9d0474833a412ee0bf7040787974ead21eb726de9caf2db7b1e8938b0536f63dd609eb06f582fac17661fb30639829cc2de6170b066587f2c3d56086b044d8796c19e61f4b05e5859ac11b61773068585eac1b365f74b95ec5e747fae1eed06119f2f6532e0893054982ccc4e2e0b9caa5ec2004124209d0a25ec5a2419260a9506b282d94179208d3044e85aca817b16b1049d8376c3f0e0a8d064682a0c15da309306115ecf6179a4c9cad9ed14f410016b3d8fe69b0f42f3a30930f75827ac18460bb30fd98796c3ed6513d11a78ac5a8a7b0a312772858c2b27b0b0f066782b3cc8325a54a89ec200411261eed0bce8c24c3dd609eb06f58308c17661fb3063985a0c15a61feb0b5587dac2f563a2f0f168330414696c3d84499577417661e5b301e87bb42f3a309304f58308c3f660ad31d03580f6dfba0d9b1849829cc67ad6fdd8fce8308c506e09eb138b87ecc1a7a093d34825af7610020a893aae826c41b621737065b85f5c14ae17ad04b498b72abbb08930bb585a6cedba0c230f7682b4c1a5971dd8fce87d0c1a860cdd301c85f5414e96edd97c690a029dbb34eb15a55db763f3a176b0b8d85a6c18461f83049e834f4165972dd8b769de742f3962ddb5ae82e842ec2085707028349483ca7d3520ae87e74112608371760828dcb53a179d05ce87bb4143a08530f2d82ecc1b56169b06118a65c2f1a0d3d053a5ad762e120e0b068582c2c17660c73053987fac13361fab16a05d576c8ba465d04b4834941c0a1fad12ea9a174119e17df3f2e90576ef3a341abf2eda974bcbb343f061d828ec3d8e34eb130e59976184a449ca32ec25a4f0ba24f531665a97683ca0969330c9f17478a631d30b6f5f1762f5a505d3ece87bace8bb0bb306d993862c8bb0ddf04b49e17610da585d92ea9a1769c32505ca42ec7e744cae0892a82ec5eb4c73a39373ece5fe7610ba0c8d0b4682af41269779d8fce8224c3dd60beb05d9829cc3fd61e5b06cd8995c1845639d8b768c24c7ead7d9d8fce82e742f3a1eed04f690d144c6a0bb306d585c6c2d360c230fc18a0dc18ba0d3d04ad829d43f66178d04d5980e2ad3b17ad288a836cc48de0872ad4ec7bac17d60bb3053987fac3cb60d9b17c65f2761a763b81047a5b2763efa6100a64ec28148089749d8f6d820ec164e7204a24ed3514c04a32b711f65a27610e60c1b2d8e5c27610ca3ceea84ec7bac13d60bb30fd98252c3e961eb9209a5dc7610ca279310b559c763c86088ca38ec36cc3fd65b1d99549ed32d63b534d2c169c1b4b9ca550d2bb691fb4a1da751d0b769c2b2ea3b1fad37ea94474a43a09b7062b8599c161e0a053ef65447618020ba106f0833843dc209b7062b8599c3f1e0a8f052787a3c2e820a6d1c0e82714a4a9) (ReplayFast.packedGroup 6 0x1fb70f2c87b6c1bb617db041d859dc3e4e09270f9d87eeccba61f13046987fb410c60cf105945242ea2160d512f055442e176e1fb72085c7eb4966676b2af05dc82c16f21f9505b28599494161edb05138789c2cc61f12a505d7ecc2d11720b8b4487becf90a420b8f6d87f4444355c0b86b2926143df629c704fd5502e1b2a09250b12831dc2cee723305db8354416f209fb06ed824ec3f6e30c90f2c82e842c721fad259951fce9de609c5042a831541b2a09250b12831dc2cee096925e19b74c3f5a0ccd067b92ccc2dee723305db8354416f209fb06ed824ec3f6e30c92f79c796417421638a779d43cc14d21e950bca91bce14aa0825170c85da4157616bb25e187b6c1bb60ccd0b9d87bec100e09070b7b823c4a5a61e850b3b87edc18ee44332499543ce2d12082504b492f0cdba61fad0fa682334199a0cf704fb85bdc96665c730bb282a542d2a4573275982edc1aa20b790f7d9f2143db61fa9110d515ce2f92095137f283254c2e60bb7239987edac2e70c932b5992614174217750f7d85fec2c721edb051d87edc3e4e08470f2c859dc17ca08d30ff68290c3d195c73af5982e842c7265b30fdb98acc3cb20bb70b3b828141aa2607306b2944cac0e7168933d987b6cbf670abb070387c9c17921fd12f1959ece2d120c930f1d87bec144e1e27065882de43fa21f9505b2859941792166306dd930cc1a2565b384d287edc8e661e5905db859dc140a0d51309982de47f5a1706af59d5acc176e4eb38fdb9dace8e6662b2ab59c28141aa216b10f1d8d3843db61fd1070387c9cbc6562b384009d2cc6e6a31cb0b1c820644d0d74b38fce8224c1b6608730b3982ecc18e61e730b9587d6c1ab60a1b064a85b9410a64f338f7682e0c2fa617431ae551cce1126086536999ad3463954b3386258792c17660a7306d985c2c161661e4b699c30645ed14d338b1c9648c13f15533856695a72ca671689064982aec3e4e399705e4524ce176e713386a882de2a2672fd32969584ce12aa2fd30ff183312bc670c933e4287edc16f209a5054a82d94f3a608d30b3b85d8c1989723386d29e74c3f6d62338ff4836943c720c4b17548292a98671763051d82a9c11a564338fe88e79a88671f650f2c8bea2b06732a90412976541436503392148dcd2c0676edd05ce500ceac6a0dab130394c52dfa71715041285a3c191e0c4f0f5b85e3c131e0acd25e19cf4e159a17fd06478313c3d6e178f2e725b74e159a17612d4a5d74e17be0acd30025974e3d6617630b895e74e3cb21f651fa45a74e2d120cc7056385b1cd2464a190f6d8376c2fb617d1052a82a1c148e1ebb0f98823d412a21f0d3ef882f22a5a70ce3066258b4e10ba0c9305ee85f742e061f0304418320c112e0c970f9b8203c113e394533865c34e112608ab06f58325417a6099cafa9c2a243d521ee5057282aa4173a1eeb05d9825ac1136084d05615cd4e12d20a6d2ea991a4ca5260b9caea9c2a242e521e890fe188c34f326499332c99564cb8a6390d0bce82e74761a341b05d982bb43d520ca9042f85e7c1c16172b064a87c24f3a2738904d2829c42d0e176904a88cdbab8a71eeb04f5837ac2fd60bb30fd9831cc3ce61ecb067982f2c2cd60d0b05559eb542f3e0bcd2dc2932742e9e7b9304d782494e7257b938bb883694e6463ea50f845ce4e2d124e851b6f82f245c321edb3b118789c2caa3c5eaac9c3584a6b165938b479a64c3ff97993848d8f5dc16356993a8c99724a93270825061287ff2a3271e250512826bc16de177104d1827c4165a1f09108387daa8d271eeb04f582ecc3f6634010fb597352a5270a8904498cad45e4a3536ae49c2a2411261e89328985e743dd609eb0bf582ecc3f661e7304c58252c3cb6178b0fa5858ac3ed60aab0f16824b42d4609a322f1898d410a6171929ac87b941c120c9504d49c0941b8608c3061887ae42cf16513844982bb42dda1eed0bcf9178cdc261eeb05d98796c10a608c305175b84e15120893195a8e434173a0bb3060e824742d521ea90654823cc1c16172b062d8214c14625b3d064a87c2412b6175b06d285ee4145a1fb30f39826bc13c60acb064d8322c12861e630561827e4f21a0e050b2c879543d2a0cb906bd82dec3db60ddb134b884ac138e16350f4c8210c14c60bbca2f1dc78c721a0bb306b987d84857171e386f5831cc2ee62eeb0fb09d75410bd6ee3843a85ff41bfa168f0692825a42f5a636325b196d8c2e9e0c0517398e5cc10627d3539b187bac13d60bb30fd9825ac19e6166b0fb59038c2dda7ad504b88c81a81c7179f19c98e1cc5dd60b510f7682134125a0e1d04b88d002b6c746a32ab18217a96c70bf905175cd8e683632b519c958d8e1742729506d582ecc2e164ea30b8a94c52aac74ea33f318e0742f5a6c631c8682ecc2e560e0521988cd7c84c57e6385d69b18c4ec2390d0bcf82ecc2e560e0529ca96364e02a2d29065c95a44e0724263851782dbcca4609aeb631c7bac13d60deb0bf582ecc3f660c730f398302c3cb6166b0bcd8236c1a160aab070291e8c9432179f0bc185bb41c1947a3b6d182e0c10ca1eed159585f4c2f3e0ba32c6c9c054934609aeb6d1c224c10a671a304d785e8c450e179f2c6c9c05493474be516945c68e1b4a1fc50bb8832543e120ce50f7285fc29d470ba1364e82eb4797e7294a351c25a410da32b504f587ecc2f1608db177582e0c10ca1eed0be98330c17461719284e5928e19ca0852a251c224ca1462eeb05ce884d4e1475b2305445428e3dda25aab051c2a2411263fd706119748c17061f4304298796c17661eeb2d91c5e74173a09ed1f545cc8e3fd21f04a991c5e74173a1eed14f55f48e13da2234ae91c308c1706382aa691d09a41801752385c1821943cf165238fb28ebaa8a470dcd3c91cae04baa95923b98682002d2470c01066387b1c3db60a3b0543830ec43d208f4b711c7e9475494e23850290f0aec4709511d295588e3db60c86b311c308c13060c2305c187d0c16862fc6b911c331c3db617870be399c72f847))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85506ca824942c4a76bab8ddc23043f2151bb8600821743ef20b7906219692add770a7b0f7d98452ed774bc336e987d34119a0ccd31699516cd2760c5f0fef87cfc3f5e0cef0b6f9046caa7640bb04dc833ec15f61edb0bed829b4150e0bdb0b638a5ecfb0940bb854482ee41aa230c92ced832c41742297b0f448239416a216db05ed830ec8a561edb0bed828ec3c721efb065387b1c96b5553b8f1d87b6c2db6297b2c9dc29b4b709693bbc6d984ec2ede65db0477584eef4760daf32ed85ebabc770cfb057d87b6c2fb61e3b05ed8a5ec45017a3ba08d950ec13720cfb057d87b6c2fb61e3b05ed938ac52f622813a1ddf72c199d543b854482ee4b3b617290f4493f6c3f3e0d5124ad832c42d620b5105d09ad6c2c5d4fdbb2ed878fcafb773db2eed878ec3db616db06638a5ec8a4573db8f288d54c14a274453eedc3384a4895ddb865885ac416a20ba135ad824bacbb7495b114091c9452f559db854482d243ce20ba5396d9c56c14320e191d14858e47e920c4b05258339417661fb316c6833cc2d166484b96dc224c6e6a166106d9821cc17660c73047982a2c2e560d5b0fc897d6af1b70adf05d787dbc173e6a5b06a89dd6c1742495b114057d6e12520c950bf69928aeeb7695b0be49256c19620b510f179ad6e8a567f8aa5adc2174192617e9050c8386411f23a2906218290c7e921fdd046985e942f7a093317e35a56e8cb6495bbf40878eae2b71e3905258592c3c961fb30639829cc179608ab05859a5843e09465b8b44832c43fa22320b52dc26e4119e0cfb0ff4910ccf3561edb0f38878ecc0b60ba111405516e90d6659b056f85b7c175e1f6f05cf93e6ca0b76c4b04675816e10021e3931198312cd3d61e4aa7cdc300410ba0d5139459c82c3ef216bd2ecd82084890a0c590be8859ecdc8a39e6aecdc5a24848a0bc90b949186c3c5d659bb5f59da6c18be1fdf0f9f87ebc19de419b05369011283370ce10f70949142e52461b06975da6e10ba6a9b2d8d879bc1b5e629b0bd75aa6e10ba176f06f7823bcc5370d5139459c82c3ef216bd3c4d833843dc2634b321994912f1371689042e958a4848a4a19354582f2457021fdd0f1d87f44156a1edb067a8250c188e170d04a656c6e1802085d3a0d958a4da360cd5056a823d41c260cf4b68dc5a24848a0bc90b9487f448c360ab10f1d87b6c2db60cc705369d1aac2371e4b0f1c5046e2e16088b05d9831cc1896087318e58dcd4db09461b854487964f3a60ba50bd282d246b3a088b05d9831cc189608731b9a858e2e8370c0105d0833843dc25feb292285d043fa216db0f6d878ec73ce536b049757fae2d12085d0f6e87e7ce5160c5931a5829ec841639e6b5f5c2004bad60ba1067087b84bdd61f4f06d785dbc989644333cd58312c3c9662330f389a7ae17660a7304c8836cc16160b8106f882c22bdd70c010544949142e8217290b6d87b6c3c766b6b26258312c1496164b0f2582ecc3f660c73053985c2c2d160bcb045582c2c16926c010fd2832549ed61faf067787fa43ce21f050fc282c229ed71fd1065885c4412521e7105579e74c2f9d6b6b84a78793c2c9e536b8f2c9e74c2c7217a532c2575ae1802085d2c359a5ac19aa0ad5062f958a414da08f4b4b5d79ac14da646b3cd58333c179e7bab0567579aeb4d60ccf05e782b3cac524a19380a829b4fb095a6b8fd29e74c14da0d2f2b149b1ac3db61e3b1140824bad8d716db06639d1ae195e7d850497591ae3cde17af3dd587ebab0d7094f3435d042c3f9d486b8b4485d242f92694b33e59a0accc5654ab2dd585dbc1bde0cef04779eeaeb70a2280add5d32ac2d621e3b069d87b6c2fb616db066387a1c8b5679ab0fa78333c179e7d84a2d5c36bcb95579ab8400836943fd2443323559312cc4660c4b0525914ac17661fb30b79833cc4cc209d0a355cdcd42cc20db3043982ecc18e608f30ba58352c2f222aa8ae55c79bcfb0a17aea655c254487960cceaa55c2e84a156171104a88333c11de17af2219988caa1570a89399582abc129e0da526258312c2c960bb3063985c2c11560b49064a82b943f9d732bae95878ec3db616db27158a5eaba570cb105a8914ac989616390f2c8593a8a570a8906258792c17660a730b858262c16160b4939a5827c4153a0888a715c7d3c1b5e44330b17598ae1802085d24c29c92c3df609fb067087b6c1bb616db045d82d1c2d0e297b05048335415aa1ed50fba8304c1359682b85d787dbc3c5e1e593ce9910cc2f4a08cf1ace9c92c17660ba118f359f2e2fd27ccb35e59f12c119d6bcba4e59772cec460ccf047790f2e2f5e7dcba219824babb97085d049d834ec1bb617db0b3d87a1c3f320e0306de87bd293970c01054482e8410421e390bcc8312c2c960a7b05d9831cc3db6170b045585b6c1692297b0fa7836bc2ede42cb84728ebaaf9971e5122a587eb4c9960ba12599878e2c9970c01042e85ac43c76093b069d87b6c1bb617db0663859ec13f61e871e9485af418b208410b1087bd457021e6f3f25837bae69708e504f8826a2c697085d0f1d824ec3db60ddb0b6d859ec52f61edd062c5152e175e1f6f2ca5c7eb4fc95694b85d69892c2fd20a6d05d787dbcfc970a89259985dc4639673e506d982d24176609f111e15692e18b21fdd0b1093792e4971e511a7085ac2c497644b05369f12e175e1f6f3625d10cc3c5d4c4b8b1c878e43fd27984b225de12c14da0adebc25c254496660a6d046787dbc69c216b12f79878baff171e590b1c57e2e1802085d0f74827a41bd20be905cb835dc3eee17f706078243c1a1e1f8104ee93a2c12d26dd30536833daeb1708010449858e43c720889070582ecc1b66098b0f2d8214c3dca0c9504d48dbac550d4e8ba3f996a2c14d21e950bca831548de55a8b841294a2ad51709cd106452a2e199a69c2b945dc82ce265528b84b492f0cdba61f4d04668333419ee09f70b7b9e22c140a510abc45d502c3f5a4b33248582544a2160c932b599702c1aca0ba104ca82de42c721efb04fd837ec17f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc730ff585eac61ee0cdcb9cbd01943f3a0ceb0ff58c1a2fb2f08931fb285e747fae0c2304e99081486894597854487e7411260c5d308b91014b28a2b410bce82e74d92e098331f38308c194a169b0f4d8266c79ae0bb30fd9831ccd46a0cf30fa585eacd22e0974b64bc2a243f3a0893282e835dc2fde089f0b4f8312413260b9306a78323c180a531706118da4c15060d3d070f825d41b560bab05d987ecc3e366b25329254c5e1002169b04cd82ecc18e60db3067585eac3cea0975068e85cd4106a0b80b48bc7cf4106a09790b1485e42c22f7e173a2e85a6afc2f1f9d0611834f49c320db30bd982ecc3f660dab0f75826ac14ea0b9d0bc6980e2c42f0a89044991f9c3cda096d068b878dc3d3a1eeb06f582ecc18e60db30ff585eac802e0bf905975005e3f3a4e190f3a9101449814fe78fce8260c19ba1743059751f9e15120893377385c943e4a0ce7046b9579ac7cf1f9d04c18308c4142099b0f9e831cc80c155e79490825a4192a172b045582ecc18e60db3068585eac9c320c8921a382222ddcf1f9d2653837e417f217f90ffc82254e1ce0c5d397352b9e17ea0e0cb973c359c3cae42672c7382ecc3dd62693044982a4cba8e7367064d8921c9c3158e7a1339a39e17661eeb1d865c39e112643a705499d19c1ace6b672bb399d9c49ea4e18abb3d1d9ccecf0b431c7751d9e3f3a7d4705a18fe5ad6cf596705d09cd9e10020a8932b3836c43f124d4711e3834741c160bb306755959efa8e4267348a8d11ab2cf170f20338255c185e162f0fdb83494acce172f06578593c3e5e7d34ab33c5cbcf4ce0a3739335e99e125e2ec13633832dce4cf426705d987bac73a5426786d985c2c9c327d46b633c593c3e5e41e4ba33c7e741bda179d0f75837ac17660c730ff585eac19ba0c7d271a5019e180216890f20825041c22091105888325c132e0a1704b38245c1a4a41a6b9d3c37b41b063e1d0bce50e9e11267ea704298796c1ab6175b05d9831cc3ce60e0b0f75821cc19160d6705ce9351c982941a784e69c80afd4f76a705d987bac6bce0b9cbb53c7e743fd60d43066e51a9e3f3a08933e538214c5f8e1e5b069e82ecc1b560974be53c224c13a639370bce5329e3f3a71c73813831742faa75272de39cc9c9e4e0c230b419fc9cae4e4bc2bf93d6a7470563569385153c9e2d367dc71feb55c9e6ad2170b0f8582ecc3f660dab04d59d8d2e64f393704ba836ac1766170b0ff58796c6ad24c46ba93c20041512170104249649af24f1eed12a65649ebc4e1eeb06f596a7417660c730f5585eace28d5e27a9138308c2d06462704b49e51c1739462790ad82ecc1b560a750bc6825a417395227844985a6c13360bb3063987aac2f560a75045a8856c15261eed25a38368c2d06266ab813c7e74bb8e66c72be385bb4ef3a4e350f4e831f4ef8557c7b5e399f1e5ed20d66a3e3d286469d672d8ade3d8a1cb08d6bc7b9e38a5a4db8d73c7a3c389c5c184636073ece5f71e4c0e3568aee3c7bb49b8d6dc79ab492f0a9b8f09690fce85e743dd60bb30ff5833742e860d6725e15c71e10020a8904d8836c4176272c72b6387bb412d23efaab63cbda43cad66c78fce8224c1b560bb30ff58796c70d172c78fce85f54ae8e44c705d585eac3f660c730fb58266ce14a0b2ca263c224c12ea60c706118da4c13067f472aee5831e1126169b3fa3c2ecc3d561feb0f2d9c77410a557478f768368c2d060d2d06118dc843ed54b47844982c5417a6179cb1a3c5eacec694347ab4a82002fa8f53153e4a5751e11260a9305615351e10020a8904d8836c43e114547b28a8593af28f283704ad87ecc15d64280b8a3c22d414e951478fce87bb42f3a1eeb04f582ecc3f660d6b0ff587dac11b61fcd066e88d3c72994a47856582bac193623cf04fc82b0af88f0e1d04d45711e11321665131e5311e2f5a7d9d1feb889a2c88f08d32223c2c7416c60aacac23c5eb4e5b9684785d083784ba020856a823c382c1a160bb3063987fac3cb6099b34e15de1e19d61feb0f2d9bb728f0f688506a18a65ab70f1f9d04499461c2f3a0b9d1af39161c1766169b062d8308c1bc60be305698e7da8b0f08930ff58796c10a616d312d4881baa30f08930f7582fac87a20bb3053987fac3cb60d9b2ba859a1e1512089304528329411ae0c4905c99f694191d6287aa438d5a2850f17f90ffc82c3ab90f1eed04f68214c3dca0b48aa43c5c2c11160c8b05d9831cc3ce6169b060d85d6c95156087860085a24bcd232210fef8331c2d8e1ec70f6d85f6c14761e3b0f5d830ec156216b10be887f4450617d0786008ff8410b96d07a79987e729a0f1f9d0ba185be415f20cdd060c829e47d920c38a483c324c19a608d33083c5d8c128616b2bf03d94cc14863e06b703c324c1aca095505f2836e411a60a431e945681eaa665ffb28039201c97861f4d046687f7c3e7e0a6d30228a5ec833616db208d835943db61e3b205d5201e2dbe08cd25e15401e978608cd0567910cc1a5d5ffba9fd878fc15be0dcd3a1d82a2417724bc3208d9676c2e521e892bed54fee139a66fb0bef9dbec17720a8925e19046cb3b617290f4491dec2d122ec12122824ec17920ddb06b2827ec9fb649850bf49652aedf70bcf2219832bacdf74bc3208d983eca0b672fb2c9d8bb02e5f70ba12ec28312c1496164b0f2582ecc3f660c730539836cc12961e5b0fa5822ac1616607b1aca9676ac1f70a8905dc83544b3b617290f4482394e2f6437b23bdc2e8452f65d85229585b6c16a21edb0f1d8e79a86f71689250c8bb04b046424515c0824ec17920ddb06b2859ec13f64fdb28dd5c5ee2d12727b05d08bb04848a1e3b049d82cec17921edb06ed820ec1aca0cfb0f93827ece0f5727baec2914ac2c960b5106398e79cf90a08ab0f1d82cec192a1edb041d8269419f61f27383dc221c642257bab03dc224c3fd244331d7587ae419ca4135042955eee11260c9304aa898f42eca17e906dc878bc3ef21e590521830e4775208d306258325412660bb30bd28864af377) (ReplayFast.packedGroup 6 0x1e5b0b2d9b93adedf6a2f05d09153c2d120c930beb825a4b55e08cd066685b7c15be0e0524a7823842dc2343f29ca9763c2db609db05ed87f6c3db60ddb0bed820ec3c760a7b06bd87bec160e1e27065d825ec1a0e174705e38269c3d760afb06538351c5c3232113198820b4ff5e0d511cf3836e43fa20bc906b29261412aa2f97049c8ed8415660b6305da85df2ff5f08cf0f179e6bc175e6baf048987d8c19c67d0705ec85ce2d75f1689042e85f8c18c641af0fee91f0c163a16c30bbe836b42d661ed905d482822f35f1fc506d285dc419126d8f05c187bb4d11d41af8b448324c11a61fa305198218cd31e47c304aa8a08c3fc95aaf8fce8217497861f7d117f82eb41c0a094306e187ef44196083d12ea88c3480ee4e0f3bdb82b7c2dc2343f0b6d8276c17b60c3b0f6d8376c2fb60a3b0f7d8289c3c4e0bc704d387aec15f60ca70f638c8443fba6c710fb18244ca25e0d510f178330cd2da16df0669912f42cc60899131e544be119e1e2f066185b7c8f86177d0f6c87dbc178a7a59298685e7410ca6b1cb517c25a4ed9e0bad3de79e53c2fae0e0525e187df4885e08cf27079953c15bd442fa03b9383c15be602f0b6f9c0be656a754f1775580bee02a58d9250c878bcad2268150fb79d404175e1f6515755ef3e119a0ccd056685b7c15be0e05380a9636494326fbd24a7878bc15725691340a8233c2fd21f6f3a8082ebc3eca0da51d7585cacfd9f0bb30f2d8224cf61e2738bb67c224c819e08cd066682b342dbe0adf07029c054b1b24a1937de9253c3c5e0ab92b489a054119e17e90fb79d404175e1f6506d28ebacf61e450d0b955033ef29e17d7070292f0c3efa1fad203b9383c15be554f28f89bf54703a335f05d78369485963aeb22518a90419ca3446baa7c2194a145554f84679953e63a66fbca2a7c2b34f29f17ad2ca7d04dc926e2a06a4a7c2b7c805a16dea8a7c21d4c61e1f4d046683334949d6e4f844997a546e820be33d27834cc10a57a4f8fce82a8c10fa0cdca527d313c644274e50b6385f6c3d760e05170c9821a989f0e0506f0829b4b4ed644f86009463c10b9784f84008796c1ab6681105d9831cc1a320e0b04398e8f2bf1f085d055a85ad43fba538f1a948331a8f1f080105c0836cc17660d7307058d3eaa71f0c01042e878d42c6a3d60aec7c2eb44c396d8f84498382c1a160bb306398796c11567d5504295a63e10ba1fdd052c8cbfaa31f5395380a96364ed1e0cb90f1a858d47561768f860082174a72a70152c6c82ae4c51e0cf5055a85ad44cd9628f8f43958a42fb61769069d9d88a991f0a8706c387b6c147616db0663823ecd029688f8bd285dc43f8a0ba3064494c3c2fa57f0f93148244abe1f0ac70b638376c2fb609a706539241a8e1f0d3b26915ec3e2ee20ba32dbb82a14a3ca0cdaa987c841c11b5630f8581825a489ee1fad30875b43eb21e0ab93ae18326415320cc72b11834d2b21f085d06bd87dec43961ebd3a4e5843ee5ba4df727075f83e3f3a0c3d0b1e838329c1f3fd70b768d06c49ea1eeb04f5999f417661fb30b858262c10d60d6b0ff58796c19e6166b0fb58236cb01e0b71061a8a322b01f0801054487e7411260b8125fb8214cd5ea6fd505a487b943de231ef04d4833742da20c3d0b1e92b9a97ef1f9d06c19b68419ba79270b1e8319410ca2a3aa6fbc2004151209b106d882ec412021f01053687e742dda341b1f7d827ac1bd6091505e287f143f660c730bab8355c2f161f4b0fb585dcc1a165c25069685c24180a0a3d0fb08295c2e3217830f48825e289ef4f77041b943dcd1ef0a6d387b523de184a5b86b87bce074d6ed50f785369b402c1ef0c25063683224b70e272b070553ddec2ee4bc2bbbbcdd7476c21635055c895ac3de95b778f7692ddad6ef6d7739bb52dde1746709cb9bbc3814179a5b851ac08ab2c5c324d22b6bbc217419260a8704c3976dc3db6083b0b2a8331c3e4e0b271fcf87c4ac2ef1fad1186893d4ef6e667737ea829b4c6624676b33bcb1bc6e8146778702949dcb4ef0c012c2182f34703a73c2a93bc2a242d1232b50f7582ecc2e161feb05a485ca41c3a0cc31c8f9151c5c320bc9049782f34b70a7622a03bc5cac15560bb30f3985fac721977b785448224cf386667d1eea8ec34173a233729005cede150e0d870f6d828ec2db66dc2aedbc2174150e098706c387b6c10760a3b045d8791c168e0cc70f9382c9c11f6082d190887c4c15720cb9146f8e97aad6f0a89044982c942e4a1f25045285b9c11ae1e7706bb82fbc113e0a9f0b4f8312417264d3706929c2dc3efa0b03060f85eb4826d70b7a39b8307c2f5a4137150387fac10360bb30fd987bac15d67936a39bc21d41c0a0a6d1c0e8e06c8fb266870b57825bc178a09693552832529a6f08cd0566993941a3e5a55060f5e4de12d20b9d1d1083472926f096916375c4de15120de704eb82d22826f080105449885c138a17150f8a83054122a5dd70f24825242e0208490fce95f5c18ba08930bea980dc173a5227141b9de1c1666095b05d987ecc1b560aeb053a85e341a3960378f75837acb53a440505d9831cc3d566346abebd0f5c3dd60beb05d9829cc3fd61e5b06cd8308c928a0d66a1ebc5e743dda67c6aeebc200415124b570f58826c41b620bb1052485924174e0b97066b8275c126e1737065b82094178a1fc5042b85d5c1aae58473963820dcd9ae7f5705d0838148f8e0a372d4e9988cd4f96cd78b4d8266c1b360bb30639829cc3cb60d0b05f585c2417420e0523e394c8c146d7f578fce8224c18467ca73dab83174880a2e9323535ed5e3f3a355733638c3da96af1f9d04499165cdcae1e9315a09cb943dd609eb06f582fac17661fb30639829cc3fd61f1b0bd58366c18460c7d271a93f9c3f056e5785448224cb0ae0ba125e182c94194a16e7056b835dc2fde171f044f85a7c1892099305c982094178a6fd304b78381491ca6686ac2bd415ca0ba0a893fcb8224aa0af0a8904499f65cff2f0c4905c987e74e72e0b9d0f75837ac1766))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010fce8224c12d208256a4082d5411aa1ed70580832042f3e085f0fd6a0a042eca08150fb282b942dca0b6f2349a2a0410a60cd305c187bb4133a0c1d5f4085c2c176608f30ba585dacb9aa179114ec6fa061512168905a485f2412e25cd50fb5823ac3f660c73048587a2c19b6609f384e85bc41946f881170cb820417926c790f1d62a0615121e5b0bad82ecc3ce6176b06459735416918281ee40832541786a080ee40c2a2411260da5043287e94135ea701368682d23a903080105449042c13620db1410061206175a7388fc40c324c15760dbb0f6d828ec3c4ed080e440c7eb511030a1b28198d5fb610337357d8074206154e32113f87782065c32737ed040c5cac3e560bb30fd9833cc3e961f6b2e6a8d0042f22172904bc829b43fd25b8539c9826bb4e0317292c9d829b4e725fb018fd28dfd3760308010fce823a419d20ae9748085f0cead1f301840087e743efa2b81066382b1c2d8e1ec70f6d8376c2fb60a3b0f1d82eec134e1ebb0653830ec6422e1010474833a415d21e773f4f836dc2f6e75697480c224c18960a4b05d987ecc3cb61f4b12b789ce3c2030a890449996fd540217250f928329411ae0b893f4f825a4104a0d4f16958fd24105e172b04558356417660c731288836cc2c96081918e56a80610020a894200826c41b627e9f04b48209544030a570f2ba08063f5a609f07058242c1a160bb30fd9831cc3fd61e5b046d822ad8802081536839b63b88032f3904496100612d208252d7f87eb4be3e0c7305798222c3d160d4b046582cac11560deb06ad9d7fc82167fff840082a2411266dff064a82b942dca0b490429879c42fda4c9f049482c2c3f220a730b3082704c2356dff844985e944e7175ffa2ff9fa7c2c9d65ff84729676a8bff0da5303d9c7fc192969ffaadf826a293ff09c10fc85c7fe15120893214f826743e661ea904f25bbfe15121f650f2c9c5fce1a609f90b54934cab5ff2e193f4f87eb4be3e0c7304f98222c3d160d8b06a585b2c3c5608ab06f58356c91fe1e4f208585f3a91ff517f05678333c2d724a190b2785a54e6fe0a89064a995fce2fe094f3869831943cb22afd11005cdfe15121689040a90a7c15ca0b490be4825c4179269bf0494595fe1926717f06699c34c11a60c1d30835c5fe4e720892a8bfc30041512168904498324cc0fe410b04979348c2d2a0b9506979e1fc192a08650fd28214c169209330b948234c179209510ff687cc4165217d134a25e1fe1126429f04ce830743e665f0f0429581fed0d6410b054485a241a5e4b3339df8325411ca0b490be4825c4dc4669bf05e45cefe15120893043287e9410a60b49048e827c4e69655bfaa5e9d62acb7f179f042f829b4b37f0cb534e95a6fe3fa24414a4dfcfea4115571bf85448224c3cda096d068b878dc1bee0a5f055f85e3c3ff2082504b496afe3f5a6abfa54f826746e5232a8a95fc5f641a4a0b033b4f9a3dcc97d6cbf84619d48c10a574bf85fc85fe42c9d64bf870282a24112664df0fa69d77c14da5fdf04b4984fc3cda0d6d068b878dc1bee0a5f3acf8ad043dd609eb06f582ecc3f660c7306d987dac2ee60d0b0fd682004703a335f043785dc4c13e092d0644834842d823dd50fb0584fe10020a89391f87f8414221e49060b87eb4e74e341b0f7582ecc42b60dcd070b5c8fead6e1fad1c0e8cd7cc87e630f06cb82bdc4d5e47ef1a0d590fe10021f9d05aa823542f3e09af0b768d06c2ee209eb138d824b2bfbf1f9d044985d743eba1623049185e4c3f260a97045b8297412ba169306c9858fc12d27fd90ffe9da94163575df85fc85fe4100a0895050a85c541b9a08af0597820bc1ace0d2f0bdb824bc14da0a2f336f8295cf53d66dfa0f29cedc703a6d0f057a87ad4136a26131db08892c157208ad0f96832b41af61edb1b765937e151248df06a48339c524244eea46fde67ce8be09693d2f9997c10620a6d3daf87bdc15ee52d52eaf9717ca33d7b5f85369d57cb8be519f36af9757c2f3e0c17041b93ddababf178317035b57e10be0e1731875d57e17f217f9050a85c54125e1fad1a0d837ac703a5db7063987bd41a166d0f26a385d3c3cce7a9f05675997e119a0ccd0fef5e97e2e7e163f04669497c14da625ea92fc2fe4115d625f970385e0c1b9e5c5fb28a90794703a7e9eba2fc2a2411261e6d04b682db41bee0abf049f820fc119a0a6d04b48367413d60beb0fd9829cc2cd60d9b21cf85b3ce76e1ef504ea838343d060b43397250e7e2ff217831ec09b684fc1e72e4bacfc2f143f8a0aef2e12821baf33f0a6d24cf5667e11820c3504865267e196a5db70b7a5467e2e9e1e6706db9453afd3f2e19271157a7e10ba09c3391187f72ed3f2f733b4655a7e4df61e8318f78832af53f3b0d0fd69347ad53f0ce5190b52a7e12d25f1f119482672c53f3893040050a7e15125c8704495727e14fa0ac2b64fd37c419b94c9f8400824a4e3760c88b24fc5bd46b025f8ebc4fd60cc9385589f8bca8b8647a420b78b84fc306413061678b04fc25a43e11409f854487a24d6015f1f843993392de3f085d046282b141afa0dd8b38fc2814d515471f844c859943d0a342b055c52c7e10020a890f84833043ce20b8105a482484f88d4d1f8f75827ac1bd60bb30fd9831cc2e16098b06b587dac2ee60d0b054485bb4cb2a1fcd29c482d241c3a4cef350f824b4186a478eb50fc200415120d21049087c24135224b6be0fc5c2c3f96363ab60fc25a418da0c25247b9cbbc91de08fd0b7e8dd04edca0c1b0fb0831cc1c0a60f706ad94c8c2ee23fc3070b961542ecd47ef8f75827ac1bd60bb30fd9831cc2de6170b066587f2c3d56086b044d8796c19e61f4b05e5859ac11b61773068585eacbee951ef8fbe9cd4ac3df1e5b04ad82ecc3f661eeb057582e74642e4a46b377c372c17960bb30fd9827ac72194aef87029913ae5df1eeb06f582ecc18e61feb0f2d8296cdc9d4cef840082dc41c1267c30fb0513be2fde56b6bc77c7bdc3e864d951103523be1ae61f7305d9829cc3fd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef7057b823dd44230de1320c8349495ddfc11854485f643ff2efe10fa682334199a0acd0f7b82bdc11eebfe105d082094e2aa0c4b0b258792c17660c73053985c2c19960ceb0455837ac16160889204f82d2411521f2904fc85edb7fc30ae366d082155f281efe1b6e98209411eee6210fbe82ff54fc20ba1372a9c5534fc3cda1042a8589414ee6fd5396a9f07cd1ce1ef6d5f0c2a241126bde17af0879b412da0d170f1b8297c157e178f0ffc9aafb7bc30ce7046b82fbc153e0c8f0ffca03045a55f5e1854487e741126b2e10bae8788c1a460a97045b8313c13de166f0ffc829b5d5c260050fbe9bf552dc20b4904f88239448361fcb0415830ace5aa0bb30fd9831cc2e7e0e0b215c85ecc1b164b1ecb70c20043e16088b39f287ecc18e60d710415821cc7635eae18fa682334199a173f5ed0858fb65c308010544be3842d021fe106088299c2ece1ff90536ad3843e9a08cd06668385d7b420c16da70e93843cce7b3d59508305b49c30da50ff4b070418f1f8e1cc7082fe43ff2170ecc70c20056ec216cd607087b5c16020c810b479564c1ac26dd51c5b7038610020a89397a824041312085726a3b7f0575420e0b5dc09411b6ec308016eb08260410ae0d5726a385d5c14da0e0b04858342c17661fb306398252c3fd61e5b0fa5822acc0f632a9052b9ecf4106e0ccd28237758732c2168f0f87829b58ac249c379d087df4161e72d506d29128c171dc5618fa682334199a0b8f5ed08363b32c3c96144408caa4ed75c961840087e7416aa08d5058083204135e0b6f0536bd9842ee23377321f9827c179a5b8504f891a4ce6c5f6618fa682334199a085f5ed085e7b4cc371bf66d085a3c3d6e0a67042b8323c189e0a6d04b4a2987c742cfa1583085fe4100a0a1521439ecf41b1e08010fd68cddc4baa16ed1a0d9ea7cf4b21eeb04f582ecc3f66170b04c5821ac19e6166b05fabc18417026a1f29c4898d4c53e73a6f830d667c1001b061efd092f0c3f5a0bcd2dc29ecf4161e89a1381782e3bbf430d8f25e187df43f5a4e0ee7d0c5c54ca220bc525e1994149d0a088f0fbe8338c3f5a8ba105e696e145c324d2376d0859542e258ba1a7078363be74349c30fbe9383cf67a0d8ef1d0c7d34119a0ccd05c7b26841b1dbda1b1479c05494327d84f6d0c789cf8460b26e6d0c7e7411261ff9775085d743eba1f93054b822dd63421f4d0466833342e7e163f0536b2686b70a89a1cf90966fc5701b1a18536bfa842c7e0969300287df53e425618ff50c25a4104adea18fd6980546835eea1d760a548556420969040082095e042e2a104c08295c14dab2a13d9e820db75430d612e808242c1a161fb30639833cc2fe659c2d950cd06da5431eeb5dc09de73c54308010544b52842d021fe105088799c14da7b3d060b85bb46836779d057e8e673a94308010fcebef0416aa1f55046a82c041902174f0536b2284f67a179ee450f428468361fad2ac991a4ba1430a890fd68d06c13d646930fd987a2419e6166b3d6a67c8610ba0c930f66832d51e820a8704c387b6c10761e4705a38331c3e4e0b2704168c844e40a44472ac26ac8610021f9d0474833a42f4e0d970f3b836dc12d208256a9087df4140a1fad05369cb54c08a78ef057b6348611260a930f728b3abaa431fad73106548610021f9d54108360411d20ce9057485ba42f4e0d970f3b834043cbabe210f34835a4162a35690b8582ecc11e6174b13776f886104a1fad3377b98843efa0831461082bdd94420bcd05d9a9883cc436705061c6988611e6174b0f758bc94761a26ef0f7b836954a820876e510c35ac721a09eb06f587ecc18e60cf30fa585aac3ed6179b0b25904d4146a08397c108370ce8298c2184498d06c3dd609eb05d987ecc3cb61f4b209a9f2d3f0431fa504f6825c46c6673230bd16a086104a09695010bc08619ce08d705f78b4ac6352471cd010c20056f8209816fe087eb49a8ddfc187058342c17660c730ff58796c13362f44dbe0c2004151287c10b4087f8418228ac0c3e0f6f05f7834bc35de0c7eb4b065dbc1840087e7416aa17550faa8235416020c810b2e835756b821f7d15c08331c3db61e3b0fd689abcc1463d81042f85e7c3d9a65bedae0e67043f5a26af28f78f604c146179f042f87b35b9020a2ecce0c224c3f5a51ef203b89abc192a0c232fa985ccc17068a810429707062e961f4b05d987ecc3fd61e5b0f4d8bd135d830801054487d34119a0ccd0b66b6304150216810ff0830443c920c17070ba15043cce09690412a2b061ace08937e6087fac18360bb3063985d2c1ab66cbefe60ccaa5e98208150b729341c170609830ba18bf1be9831f9d0ba183374e13e174b0fa582ecc3f661e5b0f95b1003b1830a890449bcc055e8217250f928235c3cee0bef04b4820943f5a0c954060c5cac11560bb3063987fac65525f1ed7a0ee505b682d740c7a0c7bd42dea16352fc775d07ce820a377da079d078e8208377da071d070a820a577da0c25a4104aab40eda0c2bdc3dee854106db6ad076682d34151a0a15042c9db341f1a0b4d06ccbe7a7d056778d070682a341866782814e5a98341c2a085d3c3f5a8881195497c7c18e60af3044587a2c11560d5b3fff8793d4a830a6d391a9e7430a830a057ca0d2864f245b941d9c0825a4104a1e570bdb824bc1512e641042f87eb4ebca601544408caa4be3e0c7304458352c165608ab06ad917fc3f5ecf81064a87e954e020b48f320c28bd4882bc411954aa904192a08ab063987eb4be3daa418544836943f4a1fad2f8f831cc11160b490b9485f3c14dadb8139c96f10615121feb060d8286c17660c730f398382c2e56088b0b39ac2041929a4418544820559f020823195487fac18360a1b05d9831cc3ce608f3070585d2c1a9616730f5c8dcd414f21e79040c85e442f921fc94240832239f031fad300a97c7c18e6088b059585bac1ab6429f38ff9aa7c953dbb8195d08caa3b7030d3b272285f6c156a16b50f4394e3c3de9b381dd8085f0dc701938184129042bc703) (ReplayFast.packedGroup 6 0xbc50fe29e0d30ae3ee712707901dc186e0bcd37eabc5c416ae917104ab7c5c74662a5413817858db22e3089306d285dc4a61a0c9505c187d942dca784f04297b9c62caefa7151388795412ae0a6d0661858dd466279d105438d9853461fa71842ea8cc43c760d3b183987b6c2fb61f270bbd8349c64220cb906be891c344e330c92707830db04e308574fc87f1c6102e17d76a28771c610ea9c71e9d885eb5f0e2a47159d885a3c3d6e085705338323dd521a4718fb4835dc3eee8890fc38c7fe510e21f690fd382e5c1aee1f773c4f621c610021f9d5198a5ec41aaa0b550baa87d5411aa08dd04f382f9c3dae0dd705f78597c3ebe0b01064085975b52197b1840087e754662f7910474833a415d217a704338365c2f2e1e770bbbbcec617ee8e10d9d8c5f654761d3b186fb8297c4a7eba30d1d8c5eb5db620ce7056b85fbc2e3e29212b5b7b6c61002f5b1054085a051121f5b1d198ac44511220d5505f387b5c1bae165f0fafba0c37363e331043a82b354362eeb10fb487e9c172e0d770fbb85fdc121ebcb0d0d8c2c9415ce0cd704bb87fbc3e3e1e9f5e587bac78e6208e10b70b4ac52d6208df0f5fb72c32d639ab106aa8379c13ae17770bf78797c10daa850cd58f72c42cda0b17049b82fdc2e3e165f4a5874ac62fc20ba7043385b9c17ce17170f4baf2c610da8250ee58efcc5c9621eb106d385e5c15ae0dd7069b82add2963086d4428792c6180217410b6d830ec3db60a3b0f1387b1d6e620bad6b98822bc105e0d670400a8cc56222a89104c09351c77fec050df98c288c2d2e0cb7070785a7c3ebe16bf0436bc1436e63a331276e75cc61bee0a5f055f894fd80a1c731d19887a3c2d1e1eb705278215c14ce178f0b338313c18ae1f8f064785eb53521e331f88885c3b4663085d064982f742fba17030f818220c19060b530ba98225c192e17370f9b8203c113e0d5f045f836fd42621f4d046683334159a3945059f828fc1bbe0df90ffc8d8641bc2084ed098ca6a412d2bfd106ef82b8c97861f7d3169bd8c41bc2bbc104277d8c7ac620d254b18758c63f5ae0d0cb18c5f655da20e052b4f82eb565a20b3edd18c21b580a1da3186399a2733463085d04c38361c10760a3b0593823ec2e2690d11579788c619260cb510ef87b34150e168704c387b6c1bb6083b0f2382d1c3e4e1f870593820b4888e08d33902820cc1866168cdc18d453db063098f0692a00c3d0631fad4418825a5af2188318fa682334199a0acd042f85e7d44220d9ee018c5eb5ef21803186ef9bdbc131dbfd18bd6a2243bfa30d550bf38275c17ae081f04b4bdf463f5a0ae373e89e27d50a1e7d1f06885f641a4a889125e1aef461802085d0fbeabb4419aa0ad504af82d7c19be0841052087b741bba0b9f0702829b42d120af5054385a1c3d0e098706c387b6c1bb617db041d828ec15761e7b0f93859ec1a760b27047d8b86464222d29065c87c4c9c1e329f0fcf82f34d6520ab1052c836a43f52168504318d53c17b1aed1ea288217419264e0f385694afc1646172306a9878fc52260e0505e69f0d535a31e27069387b6c2fb616db055d91c3b65a30dcd3ce882a1c3d0e56290f6d85f6c2ed257c32a11773461802168904a08384412220c9704cb8205cf9864bc307029383c142e0bcd0458878ec1a761edb0bed8331c2ef61e87065c829b46d3e085cc868c30144065e0d1bc4fa22442cce0a4f0f478213c18ae1f8f76487bd463dce16d7040f8327c133ea7513c4f82a3b2ea316ed695085e734ea30d2544488287c16060de125e1829b49c1e091f1feb901dc1c0a0bcd7aa8a15442dea0b1f195a827ac5dd61fb30f768236cee3a0b4f04da87ad4eeedf551ace89cedc991e0c2f06b782d3cca461eaec2a8c7b351e81f9518feb82e7dc0a1d9518600821743dd209e9063387e5c16ee1ff706078343dc4a2a2514448833dc1c0a4bc30fbe87ce41af6177b0f6d85f6c15761f27069d87c1c5c320ae306928c8442d124e0f0b7b82f34ec460ab105e487ea43fa2095504fb826948945e251e128a8946f13e09b6e128e22447495825185fc87fe43f6ec4510b1782d9c185e0ae34fc8baa4528a2d4518febb814328a30caf04ab87cbca57dc451c028aa14510a2166706f08205c3f86c050d428c7a3dd522361cc428e7e45e0a31fc36028889b41bc2e05186ef85f7d1f21c051843a904db00a30a8f06f08287c3f864136cfc8c293c109e0c570fc7a6a431f2309df6bc87de4610ea17fd209b75e4610021f9d5448a6a4416aa17550faa8235416020c810b2e85a3c3ff2da9106cf82b8c11268c9105d082094b42a6e5540c8878e41846859105ce85e74166632b72d1a8214c1766175b0705879cc19167944c2c8c27ac1bd61fb3063985e2c1a160c8914bd830ec14761ec715c098b5410be60a30bb887c6303231f7d434887bac1bd60bb306398342c11120c892fea824942c4a09af05b7879c413e23400c348ccddc506e23a5454076a472e220892cd48f2a45d52308752e72904db95239c910ffc85c54131e0ae3464882e8466ee25d5165b9e96419162f35141b6724615c6ec91e248a3244f13e098ec648e9984138a0855062a83654124a162555f0712461742789f04c792f0c3efa5fd504e298953512317d95988bc243112308752ca77c24615c60d25404882c0dba22381b6048c29b470398091840087e7411266f6f05aa85d543eaa08d50580832042cba0d9f4b88fcc44ac6a0dab0bd582ecc18e61e5b06f58266c173a179d061182ccc4f59f3118fbe9bb8b66230bf9068a85c5415c69d116e88828bc3c5e5ce5310b7744610ea52bece88c2e85ea220de10fe1900cc1b3df51185448224de2226217067e8a81c3fd60c1b198f82ecc18e61eeb04458356c2f3a51473e917c4461bc21e2ed888c20043f3a0d810fb4823a419d20ae904338365c2f2e09770bbb82fdc101e8e11870782d743f5afc11530887adbcc232a2b1f9869846a5aa3fd7044991fbc506e3b0d05ce82cccc3ddaa11a95f823db94231f4d046683334159a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2a9a4ff82003a5530801208d9761418960a4b0b258792c17661fb30639829cc1b66094b0fe58796c3e9608ab0585981ecb3b665ff04f88325416120d71058282e0416b20c44e454e8cc5145188a98600821743ed21ee904f487e9c18ce0b970fcb835dc3eee1ff76794826dd1f925f8ae794e8ca410ea0d250b448e92c1c0a0b3906bd85dec3db617db055d834ec5c32bbf10fa682334199a0ab104fb85bdc3fa2762305e468ca619ee0acd5fe860ca617f21ff90b8a87edc18021689429482d04159216b7062bb14a41bc2e5298692a94a614dac488e294f24a43fad8529c49485b9c2fde169f0647b58a4183ec9298566a71c31253a33140948219c2eee0bf7070787add9422ddf0c094e8cc5ec520d5504f382f9c2cbe1f5f0b47a20c5a7e1f62985b38359d2c51d629d198b1dc32c53b9b1519882b8de4520d2537648215c149e1e8f5df882b34131e8a298fd6a3243e4530caf0b17a8cc5385209370fc7b8825ba229ff105d682b3504a19c29d6148795de851ac29d198821d5ba22a660fa14e90a4131e0acd2ca782eb52fe1a429f104878bc175a0acd2ca76e0a68a9e0a1eec14c7fe5d5920bad78148287c159af790f814feb243e9a08cd066682b342d9a16df056f8205c2fbe09df0ff385f5c173eb7c947e4ccaa4104ac880dbe4ecf242f8a75e5300a97c7c2ee20c7339f282bcc3d160d4b0595822ac1ab68d4979e4e4e048bfdb3c9d19882ebd3d92bec905dc828141aa2671f0b32878ec12760b3b041292cccbe3e1edb06ed820ec18e60cfb0f93827ec110e088b0f15822ac1536321104aa898f4fc0e17e90be49b81cead22a410fb785d651a421e5905616fb26119ed5890f1767b2614aa2e19380a82aec104a1edb0f1d87bed4d92b549046769b261802a33106a8bbd23f5938871040b87f9c2faef950f564f2b25aa921fe6e564ecb252592d5490beb6cb26173e0acd6fe864b261802a33136e982094102e17df04ef8287d77e208310fa682334199a16df056fbd524119e0d5105029c0549432e5890fd697c7c18e60af3044587a2c3c5608ab06ada3524175e166547a485da45c32720b055d87b6c3c76ef49845885f44850a589ec7a4c300410ba0c9351988bb043c76093b059d87b6c1bb6083b067d8791c168e1f2704fd8221c105a321104aa898f42eca7e0705cc83664192a17c90fee85d0414ca1fb506699911b1a937fff0f177d527cb12b549a085878bbaa930acd601865526180216895198821d5851271bf514487d34119a0ccd0b66aae243d6217b10fd8821c43d920da70bcb82b5c2f020c41062b858dc186e1ff96dc4bd12514921fad0b2b8a03d110232a92f8f831cc15e6088b0f45822ac1ab609573fffa312394930cb5272262927ab12a331041287eb4ebca601544408caa4be3e0c7304458352c165608ab06ad917fd1893a54105ab7d12746621f7d15c08331c158e1edb06ed878ec14f6080704bd8241c104a1fad25999d794c02a5f1f0639827cc11160d4b0b6582cac11560d5b4bc482ee52702cf811e20832548bfe09a50f4282d5b2f1316b90b2b99c7c3d2a6f1f04ab9bbfc3eaddb8985028595dab120956d5c4c5a241926a331533085db43eda0ced058b824dc17ee171f0b2987e3c1a7e0c3f0ffc96e158b120a050f6785cbdab13082549c0b96263f5a88811954716261802a33147448200c1c062b81066382b1c3d8e1edb06ed828ec2f0e0a47061da7a241aa216512f4f85d041aea7822cf44e8cc411620c8d0be894e3b1d130c015198a1544150e16870f6d8376c2db61f870fd682095110232a9694487b3c1aa208b1064685f4443d1d289a08585cbb25130c01172b994a34513bc894e4470a2746620dd70b2fa9983791317a70f3bac44339138c890f588369c15aebbf0c644e8cc54cc20b17049b85c7d77e1e489856b834dd77e1c489860085a242fb2e2090f5885ec410e216c90f648369c2f2e0ad7069b85e041882bbf1042ea8cc43e9a08cd066682b342c6e0c370feb9b6a41c0ad909458482a1c130e0d870f6d820ec14760cc70f9382c9c11f632113b1c9c8131613085d0649a8cc42dea3581055a87f74198e0ac70b6387b6c1bb617db053d835ec3c4e097b0653832e415723211052c87c4c2e260863046985d8c17b1d909842e8324d46620d51238fb98242dea3581055a8c1cc3fba671f066385b1c3caa17950f6d85f6c3df60a270f1382bec3e260db90b31820cc3ef1e609842ea8cc4150e098706c387b6c10760a3b066387c9c164e08fb1908832e521a23acb0b897882780120b2505738335c12ee1f1f5df8a8cc43e9a08cd066682b34163e091f050f82c0c1c0a649f06c396744e76e4c8f051d9d404169e74bf061787abc11f6f55106d282ae42e5617e93f677002746620ae36e88a7fc5bfe30acd6e3867fc7466209df550887f9c3dbe0c1f06cf8ff4cdedd97f18b3387e3c2f5aa33145308263bf7e30bf906176efc797e2d3f161f882ddc3f5abdf0e5f8f71c410daa4710ff7af7c3a7e30d550fbb87fbc3f5ac8f0e1f8c7eb53be282516ca86f7c704a2ef50eef8c5e9d62219df1840082a2546629cf10b4085f843fc20c1106d38379c162e1697070085c043fcea9f10ffcb1dc414cda9f1d198b47c414ce0de1360fb7443a3e317d90412a8cc415c68c9105d088254173a179d5198833843dc2297b0b6d82f6c18761edb0bed828ec3c760a7b0f7d87aec15f61ec7170c8ae05b9e20855049285d9d49c21e675198a5d443dda0c1731f098454143a0e16ee78e8cc581219cf18544b83c43ff2dfd164789e27c3f12082526a38382c1a160bb30639833ac3fd61e5b06f58266c65526032e478e8cc417ce1ed706eb8597c3ebed790f078e8cc55ee20d5505f387b5c1bae165f0fafaa2442d1daf71d198bedc504a21eb105d38275c196e08570bebb1dc61bc20ae36e887edc7bfa2fc7145b882e9c2cce0d2506f0b734316e3a3314138b0dc43d620937065b83494c61dc371a4e182b8c1a4a0b033b4f830042d12a33106f08381577a21fb1043885add0ae2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce9057485e9c1b2e17970f3b837dde76190398f588369dc911a0398466833342d9a1ef74fec82bdbbfb30895419467f66131a09cd57ecc7fd5f1b209c50f8abef64157e16bf6ff887b7c104a87d9eb1485e3bf7b38bd9054f85a7dbfe20c1f0412b58a4191d8bd98fcea8cc57bb208dd04f387b5c2ebe1f5f7418820942d1dbdd9faec82a5c2d2edff10ff382095ac520a66faece8cc50bb2acd90707af225942208250f5b617661446a331041282f143f8a0c4f04f7859bc1c0ad62929ca8d3ace5b275d305d08d0fc11c216e1364e85b6c13b60bdb0fed87b6c1bb617db041d85cec14f60d7b0f7d8201c160e1f470f1385a9c19760c7b068385d1c178e09a70f5d82bec194e0d47170c8c8454662082d5c2ca5aa4d75e3e292e236b36615c608256ff8b65a54662f2595614ae0c452f66511053699413f1b309690571a106410ea8119606c8795418aa2e196a0c82aec3db61e270536b0e6381b31f9d0449a8cc5a6b21f5d05118588c1a46d6290627af06410aa09250b12978ed18b2d4590b37827bc17420dcf0ff48c51c17961fb30525820e43cb208aee9acc7e754662ee59046e87b5c17de0a5f0fafba0c42d1e8d5956148215518b18d59d19882e8452f616db05ed830ec3db617db051d8789c15f61ec715c0a256414daa3311e8e6256610aa09250b12b5164135e0b6f0ba787fa4145e1f650f2c8ebac937e0838f72cc20043f3aa3314d2c823a419d20ae906cb879dc1bee0e0f5e44b28443d6e1fad7e086696780b2f2596b148323c2f1e9258f92cc293c16060de13e2a64967ac52fc19042a82494bc761f0f462c82e85a8b20b0f0fd69e6bc2e1d8c59d198af684175a8c90ea2ce8cc43dc2297b067085b6c3db61e3b375d6e16610ba0c9351988244c2ec608e3046987f7412ca084304aa878cc5d927b04e02cc5f655b321655042a82815ae329d99040082a25af3209b106d8a8803af330a6d43ccab0a4179ed589065761e6746620ba114bd85b6c18761edb051d8789c3d8e1fad7eccb0e64ca0a2b817308a7c638733085d25228324bfb33a3310fbe92fc4a2019d998544ad6641125ad9985448224cbc76e5995accc79b412da1e372d5f7966610ba0c93438cb5c65f8320b230b9187c8c11460cb75df8829b5c3321f7d121fa6b441625e199860082a242d121fad259998054be3e0c7304f98222c1b160d4b0b65878ac11560d5b604c82f3c2d720cb5664c9c054da5242453fe1a62642e821edb06f782d1c135a0aad0b7887fc4183a0bc904ce85f243dda429f05a49bbfcd3fdcc99d19882e843dc2297b067085b6c3db61e3b053d87bec100e61150b328a0fb31330c01380aa6b44da527fc3068987b6c2e8209950703830241589c099a085832bb0133c8812599878e595521638cf8cd7c7c18e6088b7b8c92ccc9895f71984a79cbec3c9dd719d19885a7d7bc2ac2905d6924530e3309250b12b746411ae169f1695825bc2d5ebde10b95822ac175a0bb30639a65a43fd6164b05d08caa4bb09dd19f68c832dd03d1ed19c0f4a8cc42eae0d570536a65a43dc2297b06709a11c2db60e0b04858342c3db60bb30fd9831cc3c760a7b0f7d8252c3cb61f4b045598454c0f60a56c08cc20041512a331054085a043fc20c110f2482524152e16976b148299da832f4192f1dbf0641b2a09250b12b286557c20bad4cb47286746621ee114bd833842db61edb0f1d829ec3df661155a0c7f0674662bc19d6148a5ec18760a3b0f638ae0546625fd4fa0cc281568338ac10f337506618aa176905b4ab0a43dc27ddac20cee7a418aa0a55170c82aec3d761edb0bed835ec3df60bdb0b63b0064152edff10ff3700663f3a08935198acfa4159adff1300285d7414461e230691822dc3efa73d31a1f94294cc326815065c827bc1b9e166f0457859643eca0a451c388ebab67d31edf05ef8307c11ee17d706cf85f7db062d82905d082cc58bd2a331644087eb496661e390b1c85fa59552589f0467717a63efa610105d6b73a373d39ce96ff887b7c3fce0c1f047b85f5d77e20acd06cf85f7db06217d97f74a07a7cb1279baff74f60a4174296e9364e87eb4be3e0c73044585bac1ab69ae9054465ba615120bad6e7497c7c18e6088b0b758356d35d3c8812599878e42c72c2e90f17b1aa41b66235305d9baaa4d57dc2e9854482d2413da4281355f773a66afe32a8ce74c2a243f3a0893519885d743eba0a230b118788c12460d230bc987e4c152e08b704ae8364c17be75d30566821b4e7a61f7d069283814a72a463905d08d0fc11c216e10b6d8276c17b61fdb0f6d8376c2fb6083b0f1d829ec1af61efb05838321c2f0e1e27068385d1c134e0afb06538351c64223aff3d2c820b4173a179d060e82bb572d217290f5490ae4a48a3e2905d9832c4ff3a2f870526827bcdc0e0ce30489906bc17ca16b2dcb4c94dc1511d9698befa00c332d3a3317750821557b41c9698600821741aaa0cd5056a85b541bce09d70bbb85fbc3cbe08df04b4a0ca5efa2b2c90fa682334199a0c5f0fcfb19a4104a86690f47719a7b4d2866986f082c0c1c0a5742ed34c7a3dcb120a6d0fd6b2204966660152f8f831cc11161e8b0f15822ac15360d5b743482aec2d761edb06ed82a1c2f0e0a47194badaa417420c1d0b1c878e4133acaa9057687d3c1aa20c8cf434c5a25c7528fa905e485ca43fa2713704f6825c4133a0c1d0f268311c3db61787064685c441aa26e230fa763ea746620951064685e1c3f0e08470f6d8376c14760cfb0b4385fec652e162f05d0b56243c721f4f0bf4828141aca263cf1d4c2a2411260aed04ce83075535217c905a4824743d520ca904298325410ca17a50fa782814d6520ba10b1c878e41112daa907058ca1d8d51a9a98b448324c193a0bc90fe887934188e1edb054385e1c3e8e3297040e82e842c6616390f1c82a3595520d510fa76daa61286164ceb54de6ec7a3996a98b8e87f4410124704e354c20043f3a095906ac9b27bb5531f9d46909727bd5530e0b06548222395531f9d060c829f419b9) (ReplayFast.packedGroup 5 0xbbf10fa682334199a0917050bb8be416ea177515c08331c158e16c70f6d8376c2fb6178705238329c191a0a8d0f26825342c660cb3046978be63f5a0a6d040082a2418fedce9053f97c7c3ffe0c730bff82bcc13e60d4b0f15822ac18d60bff06fa837fc10fe09ff0f7f85bfc15fe0cff047fa0264966616b90b1c878e43f7eb2a90fbf82efc2efe167f05bf835fc12fe1e7f0bdf822843da21e890f9485aa4155270d33ac571de6102e0acd04b4a71c376f39b7904b4aefc336f3a3310fa682334199a0acd048b8285c102e09694ebc8ae04198e1edb0f1d87cc414aa08b0cebcf35e42cce082560bc735e610baa33107028349411621e3b049d834ec4e021edb06ed85f6c188e0cc70fc385dec197291790fee82ad412fa094cc8bcc21742c6a16bd0546705e746621667653c8215418aa0d9504928589419621f670473878ec12760d3b0f6d8376c2fb60cc70b3d827ec3d0e51bb05b3910cc12cdca79d198829b5c461f279c93c82f5c12bec968c93cc7e74112688790bae87d7414461623049185e4c3f260a97045b82adc3d7e525f0418825a462d6173f4fec858fc199ae8796b148ca6c17bde879862782095bd420c4ec43ce01e43ff208956fecb7fc41a6e16bf43ec87b7b00f386390fa682334199a0acd0b66b1ee56f72963904b4a9ee36f730da7058b8385d5fb20c16d3dcc2b8df771c7b98bcb82fdd4071fbb9860085a2599721eb10fd8831c43d920ad706eb85adc3fae0c370b1ba0ee444dae528c1dcc315c104af1b905d08dcd41b66087305d9831cc2e96172b06a58356c14daa3314aa48215418aa09250b1282d5c3eae607b0b2bb29246191f1b9853687eb546624b3364408caa4be3e16390f1c831cc11161e2b04558356d95520cb56e5cbcae4168e17470f6d8376c3c4e0ac704539ca145702321105ab85c4da5520ce30fab7cae6135a16ad0671830743eae6abf2ec2827b43dda429f1675772e6124a162505abb4aa43eadccb9c49cb62e50972a4b957ec8597c137eb8b8d25cc7cfc10beb8b8c25cc78fc2f3eb8b9eb14aa2e3b173171f068fabf641c3da8b9d198b44e452f60ce10b6d8276c17b60c3b0f6d8376c2fb60a3b0bc38789c2e8e0ca70f638ae057a72d4191908a9ce4106e9fd9051b69ce7d6720d8f0412829b54662c8811954b5aa3d6739fd905c78209414dae58951989e6ed0f32279f7308828143f5e5a0706776f4e62d120c930bb687db411da0ced049b87e3c1a7e0c3f0412829b54662c8811954b4a243d9e0d51065a83234155a1f6329c7624e613be0adf57ec85b7ba273d629645487e3c1a7e0c3f0412829b5466295492dc283154124a7f49338f831bc2e5e44330f67658e62cda0d37049fabf64107d863984b4b7fc50872a239068b878dc1a6e0a5f0b5f87b7c5682d62906f5b68c42f1da2398544bf0e43c92c438fe1ce40e5d8721ed705f7aefc3d873c439046b85a7c183ed629064791c74104a0bb30b958b4ab88731fad4ef8610e610021f9d51988360411d2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbdf9059282b9c19ae09770f8f87a7d77e1c285defc87b9c2dae0b77040f87d34119a0ccd058f8247da7f20a8f638282e8452f616db041287b6c3df61fad5efc82c9415ce0cd704bb87fbc3e3e1e9f72c485a241926bdf9059282a943d4a0ae7066b825dc3fde1f1f0f4fa026496660b4f0f1c828141aa217e905bc71c17cc0a1f7d0536a8cc57bf21ee70b6b82ddc103e099f15c08200cb70a0cc70b6387b6c2fb617870fa387aec2d120c93064eaf7e41b921ee70b6b82ddc103e099f0fa48794c103abe05052abc414169e0d511071a7a242fa20c4d34917c4177bf20b2505738335c12ee1fef0f8f87a7d27020c2edf02ef7e4164a0ae7066b825dc3fde1f1f0f4f99c7c185ed58905a7798177bf2b205050282d3c185ebdf9059282b9c19ae09770ff787c7c3d3ed588d902c20943f5aa3315efc82c9415ce1ee7066b85b5c12ee0b770ff78207c3e3e1e9f04cfb2204c02a75e5195497c7c18e6088b06a582cac11560d5b0536bb684b70a8f41054385a1c3db60ddb0b6d82aec198e09fb0b13a4a243caa1f137bfc82d3de792345f0f577dfe618021689042e8324d7bf20dc90f5287b9c2dae0b77040f8267c3ca679291071826f42fa242850b3174fe77bf21ee705bb8207c3d3e099f06f0a94a37bf3cdf90bfb8243dbfb209694454737e618021689793c85904128217e10708824441a220b1104e482e9c10ce16e705f385c5c3d2e09976fec8324d466208315dbc82e858ef20de10b33825a4104a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9695efc82c9412ee1fef0f8f87a7d7052f585069282a3beb0bbdf9049297d243d5e8a850fa682334199a16cd058f8247c3f5a0a6d5198af7e43dce16d704bb82ddc3fde081f0f4f8267ddd0a5b85338f82d3c88660c2ef742ef7e4164a0ae7066b825dc3fde1f1f0f4f82e85b9d2d2a8e342ef7e4164a09770ff787c7c3d3e09695c14b0a15150b) (ReplayFast.packedGroup 0 0x17bf2fbf163428271418aa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6f702f7403da03dc1eed877703bb41bba06ec05ddc35d815da02ed0e760676c09d833ba08ed04ee00eef00760f6e83b743ed80dbb07b60d6e81db415b805bb86db0737419ba04dc0b6d8237003743eba036c1d6df06b602b683d740eb832db04b60dae805b43cd81cdb819b069b414da026c1c6d831b011b410da006c1fade0fac07ad0dd682eb00eb61dac0dad02d6866b026b700d60f5683ab40d58355b05560156872b41958095bf0456005687cb41e580e5b0d96059680cb43a581a5b814b024b4025a1e2c0e2d818b068b4145a022c1c2de0c2c042d0416800b07f360fcc07cd0de682f300f370ee606e6817343398139b00e60f6683b340d98359be0acc02cd0e6683330133608cc00cd0fa683d301d370da605a680d343a981a9b02a60ca68253402983c9bc1c980c9a1a4d05260126c3898189a044d04260026e1f8c0f8d03c686e302e36038c1d8d06c602c6fe198c098d00c687a303a36068c1a8d054680a307237064602468223401183e1b0786038686c341618061bc3a181a1a050d04860086c3c181c1a060d0d060506e020c1c0d0606810302036000c1ff507fa81fd06fd7c17e807ea1df506fa02fac33e813ea01f50f7a077ae06f41af5057a80bd073d604f408f5007a87dd03dd781dd06dd416ea03741d75835d015d432ea09740175c3ce81cea06750d3a053ac04e838ea0c75023a043afc00e83f6a0fb503da0ddac1768076a1db506da02dae19b409b50f5a83ad01ad61ab40ab5015a872d032d7812d022d4016a1f340f3581cd06cd4166a03341d35c1a680a6a0935009a0f1ac1c680c6a1a35051a011af870d030d4086a0834003583f501f5437aa0bd403d5c3ba81baa05d50cea04eac03a83daa06d50d6a056af016a026a8235401a83eab07aa03aa86d5416a806ab83550155432aa095401558795039540ca816bbfc34a814aa02550e2a062ac08a810aa00550fca07cae07941b9505ca80e5076560d9405950cca82650065787a503a540d2a1a940a9580a507254192a04940895c01283e2a0f15038a0d8ac1628062a1d15068a028af8245004543c2a0e140615868502854042a1c140c15c0828102a00150ff207f2c0fc837ca0be501f20ef2f06f202f28679406b83abb00f20f7283b940dc815cb80b9073941aba0ce404e5823907d941eca055c0765f86d902d9406ca1d6409658059079940cca1a640a65c04c838ca0c6502320432c00c83f4a0fa503d20dd2f05d201d2876941b48334b0cae04ae826943d481d4b805701a94354a0aa402a58729032943cba04a408a5f00520f9283c940e48364b05920192874941a480a4b8249004941cba1e240e25818906894144a02241c25e0c2404250412800907f160fc407c50de282f100f170ee206e2817143388138b0f62076281b106b17f056201628731419880cbb026204628031434b83e8b83d101d14368a0b4403458751035140a8a09440145e1e440e45032286910291602441c4506228111001170fc207c281e143708170b01c20ec2836140b08330be098401850f4283a1029760684025d0e428321012170442004287c141e080e0b0d82058280c141a080a0bc1208020a1e0507020302c3408140a02050e020602e04040805000287fe03fe607f81bf901fc877e037e7e05f819f904fc807e07be60ef806f90e2e82be073e7067c027c823e401f018bb03bc0dbc82de406f03af3c1af00af2045d042e0cbcc00b83f3a097900bc0f3ce0e7806790d3c829e009e61c7808790fdc83ee01ee7c3770177203b90edc06dcc0b70337209b907ce03cee1b9c0b9d00dc82ae00ae61cb80b39019c874e034e7814e064e4127201381e39838e018e434720a380239c387018720439041c001cc3fb01fb207d81bd9ff05ec01ec877641bb00bb30cec04ec807643db01db381b606b6415b202d81cd983360136411b2039c1d9de0d9c059d0cce86d600d661d580d5902ac86560256700ac0f2c839640cb034b3052c012c8716418b008b3e085800590fcc83e601e66099c1b9905cc80e60366702cc0ccc8266403303d33074c034c86a6415300533c393019320499044c004cc3e301e3207190d8c00cee0b180319068c81460246601181e19070c818606867e0a1802190e0c830601066081800190ff483fa01fa70df405f480fa43bd01bd302f40cf4827a403d03dd3c1dd00dd21ae905740174c39d019d204e904740074e1f681e9d07b481da06da60b68036906b4815a065a7c12d002d21e6907340334c34d014d202690e340634e04680869003487ea03ea607a81ba905d480ea03a7781a706a743b520a9c01a987aa03aa40d521aa80aa9c05500952029d04540054c3e501e5207281b29fc3938165203290e940294c125002521e2907140314e1a280a29064e808a070a60c280429041481270227787f203f240f921bc80bc980f2077241b9205c819c9c1390013a1f1d0f64078ec1d900d921ac905640164f873203324099208c80f4981d206d24169203481d49c1a900a92194904a400a4c3c901c9206490d240524f01240e24831240890109300240fc483e240f10371382e200e243b120d8819898262006243d120e880689f86a202a2405121c880c8981220222401121f080f09c0e1036120b0901840e84c1a100a12090900840f04f0704030486824141004130e04038e8302408101013800207fc41fe207f01bf182fc00fc43be20df005f1f0cf804f8807c43de01de303780d7882bc405e039e3833c023c41ee207701b7182dc06c7406e21d700d71e0b1c197104b8805c00c761e701d1d07388347019c70d380538809c438e018e30238028e821c001c7f87ec03ec40f621bb00bb180ec02474023a1e1c0e1dc0c383b621a1d00d80f58c1d600d621ab1050e0558f01580e58832c40960043b0e0e0458802c43e60183b810703cc40e621b300b3180cc074c41a6205300931f00980f18818c43460146301180e18830c40860103b820c000c43fa20fd007d186f400f44003a0dd005d1e19d009d100e887b403b4606d01ad1056880b407347066802688234401a03ea307a803a886d4406a03aa3f06a802a88654412a002a30f2807288194434a014a380940714418a204500851801407e441f2207901b91e0b9003910ec88364016461990099100c887a403a4703480d4882a4405203923064802488224401203e23e0f1007110d8880c4074460d10051104888044078470ff6070881844342014230e0806088104400203fc3c1fc00fc21be105f001f0c3bc01bc209e100f00f70e0ee006e10d7082b800b860ce004e104700070fe1f600f6103b086d802d8603601d6106b081580658704b000b083fb40fd83cc3073003308698414c004c3c38c018c2046104300030c3f401f4207a10dd005d0e03a01da106d08168066861bec0bed04d080fb00687c3d401d4206a10d500150c3940194204a104500050e1f201ded06f683c801c861b200b210e908348014878248004843c420e20062186880288404421c200421c104000421fc103e00de0c178007821dc106e002e0fc3380138201c10f600760c0d8035820ac101600e60e0cc004c10460803007d060f4007410da082d000d07817b075041a8205401941867b0250402821e400641c3480148202410e200620c088000821f8107c003c0f80e0076041b02058019818260006043d020e800681c3500150202810e400240c01003e020f0103800d80f05800180874041a000a0304800080827b43c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac905148209452d2177d1a448dd443dea0b6b05d6858cc16e61e71043087c2252d3088913e487ba410c20dd9068585c2c3e161633059985ccc12e60af306e5823cc14920865043882254121208e505f84dea618020ddb05ed85f6c2f36085b052d8281c160e0c5b13388a6a6168216d1055a825327d53080105d485ea43c2a17151ee88b80415e616f305cc858cc12660d0b05c58276414420af89f94c20041912082517a489f244ae22c29062887b44159216c904d085e045c020a330f1985b942c6609330f65837ac171608950fa182ae419f12c298600834c417223c5105a087e6c10b60b07058e835326f9317ed0b8949f2610020889064487f8c184216d1055a85e04129a0a3306998341c2c660b330bcd87b2c1bd61ef3044d85d6c1a621f910564828a4149208651464c22543dca20c98b898fd261b061f4297a4c200418023a490bc0830841732257104ec8342c2c660af306c58b92416820b911df8834c25c931f9b042d82c1c79113a499ec485e7254930c01055085b842ec20ce106fb82d04104a1f9b062d8216c14b60b070bed8353c1002179d1b4485e047b130a330f99858cc11660d0b04758376413b209e90bcc823726d130b9904ec8342c2c660af306c58f226116a3bf104a64d22610020c010bbe82d0c2c7e0a3f0fff85ffc1bfe1eff057f823fc3efe177f15388a7c42dc217610670837dc168237510fcd8316c2ed61f6b04758216c14b609330599822cc160e17db05c587bcc3e661781045a825341a9e0b991df8c222419120c510f6882be4159216e50b648292273e32cf106444a7c6191224f10b6882ad4129a0d07058385e6c10b6175b05ed8d20459e30c69053482b2249e30c010644895c469020c6905348f14415920ddb0bed85e6c14b60a07062d82a346ae30c3505a0495c61802175b0fad85e6c10b60b9b070382d044ce30c3505c882a3254e308010600830141a9e0df71ba882dac3ed608eb0b1982ccc11660d0b0f6587bcc2e561f331ee882fd42f021fdf061082e6416fe0d7f04bf879fc2cfe24b105a083384186a0b9105468381c10b60dfb0536827d249630b9b0fcd85e6c10b60a070f9d82c1c16b20bdf043f836fc3d7e0abf045f8c4c42c620c31054682dd41299313184d0820942dbe0ad90f1f834fc167e173f0f9f832fc2d7e09bf0bdf829fc2fbe1f39045c822543dbe0b7904188277a4fa316190b1c4ef4611ba2bd18b8987dac1666089a9ee8c2224175217a905244974674820af29ce8c2ccc2e1529d185d285ba4112a3ed18f658372c2c660b3305b585c2c6ea216d89168c5d8c79a325510bf54b34613f20d4e9a68c58cc3d9524d19d6087b2a71a3161d05244a3462c660933044587a2c5ea3093906dc4dd462f3a0cfd1c484ed4612660caa95a8c292414a2178091a8cc84416d53d51860e85ab25aa3226104b54d54612ca0c2892a8c2ccc123539518b99825aa52a30b330f354c54616ca097890a8c30142c713e518b198362c15f1365184fa899462f3609fa9d28cdc845d012a5184ad8c9461ab6178717404f14618023f0106444d1462fba08131f9085f8c17c60b231fc8c218c2f252f91840085e7410b21f99046e85e0411d63d91845987cca5b230a5b05638fc824b231f9d04ad8fa441ab617870bee4fa4610260b9b062d8c0442f360a5b04318251c158e1793059185f8a4923294105644e2463dfa08dc9448c322410261f1d041482b2419e2081d05f2835941aa61e549188c7f343c593d1185e68b44610a208b09a88c20043f5208950f658372c2c660b33051985c2c13b23a1184d0821842f0132118b19829aa44230a6d05f14f0467a821eca9608c24cc17153411868c82464702317dd06ac82d0260230b9b062d85e6c14b6094705638ef867e420be295f0cfc842fc533e185a08264415913de18fde87de25bc3179d0bd782b343f52086d18a082e3c41c208fd0b7e8237416d6176b0b19824cc3d96090b05c582254178a28e18fbc8f3042cb120e199308225456c20a0f1230826645a812b619f308ab0474823d61840085e7416d63821046e8a7042f8209c106dc4f9863d060ac31fa0837ac103216331c104c986179622618b9987fac19852c6186d08d18618c217809230c3224178a1fc505178233c14321e650bec822ec19760abb0bcd8216c14b60ddb04dd8231c3f760afb059c8fc842cf21e550bc882f9415913aa19f90879525543179d0f658272c2c66093305b5836cc3d1608dd054887a0c3f713f218409830cc4e413721958082e1a4e4308330bc94ec8612320d191d104cc861912175b0fad85e6c10b60ddb0fdd82b2416ca16789090c5bb417393e21860087e742c321e191d10c2d04544317dd1910c256c1ab617869e10c5e6c130d2c2185b2835e268430a0105484908611b608b09c10c20042f3a0a3305b585e04738208dd0f4182b0c7e8217eb0b9e82ccc12560a750f10825d273830a5916a04a7062f3a2d41063e8330c14ea17eb0599824aa7583163305b54ab063d16093305f58330a798308010fbc8348419f124c186dc82ee417060a909860c5b04152120c18bcd822ea7e830bb905618dd063d16093305f54ed0615922b41859c87f6c3cb60bba9ea0c58cc3c952d41866187de41bd6163306c54a5062f360dda98a0c27e4171d214186ac85f727c831f9d04818300c2fb9264184e68d202748316331520c37ac198532418bce87df415fa08dc9620c22243fc61e6d04b682672508308890ff18344c16260a4897c0c2224113e17af05244ee063f3a08bd054c4ce061162218104fa4f606191208b10f9887e4415a20ac894c0c7cc43dea2181846d8fa0614b60bfa9740c7e7414061ffd0bee4ea06199a0b8305614ca06179a083504fa4f2061c0608030bee4d20618020c890f98822c42da21ed11f80c2e443f22370185a082b2418b62b01852d85f6a66031f9d0bad8236c2f360a5b04c382aec2c7217d9053e8240c2fb92e018400822241ade0a1f06af85e0414920d331600c2ccc3de5340184008222414660af30bc085fbc1491) (ReplayFast.packedGroup 6 0x39f49606c20042f3a08fd0b7e8237416d608eb0b19822cc18e61f3306e882f443e821ea10bc04f7d6118609830b894d7d618ca0bb892fac279413a539f59d7a85e7253eb17bd046e4c7d615061e2304a94fbd6100208890b28825445a093af58bc68230c2f7a083d046e4f3d611120b9d1a7ac37243e1124f5844487f8c15e6171b1be4829227eeb2505164a878446aea1f950fd48a7c42cbe34251d3a4b5d674820a329abac7ea4506a0c551fea8a6d454ea2e749f3ac58cc48692e759cf88dea42cbe3a758fd68e65254eb08010535879ac68f216330599837dc14661f7306818e7c418d20ddb1e2885e6c184208bb0bc0828e43cb20caf0fd6879c4178a1f0894dac2004111226350535859ac3cd634790b19824cc16660df7051982bcc1b1617f30fb98340c73e20c6906ed8f1442f360c21045d85e04147208c104cc879641a9e0caf0fd68b65411ca0bc50584829242c520af8931ac7eb4732a29f10b2f4c8d618e616731e1ac58cc2e66096b121ac7eb4520a2fd4941acf35445aa37d51feac2144151d2fd59b6a82e726fab08890fc88ed5475aa0df71a3c820946ea2290505b587dac2c660b3305b987bcc5dab22a505244db563dda26d5998a8367275ab348506fb87e4476a922d58fd68fb9279ab08510fc882a3c76aa0df71e4a828cc3e6616330459837ac11d63fb89daac301453e231550b2f48d563d6a0b409eaac29ac12d616330b9982dac3fd620e498aac300411120c890fd68e65414d6166b04b5858cc12661733057985fcc3fd60cc30bbe8b65414920a2905648f1441bb6179b0bad822ec3e620ca1051c4b65613da086512cac29c43f913995844487f8c520a0b9d06ce87bb42c3a0a1d1d4ac29242e260df304598326a792b3a1104004b25610021fa912b28a3944a2a1fad1f728301466c92f15960087daa6e2b0df3050e822cc19361712998ac22243fc60af30b8d8e814149125158400822243e3a1fad1f728b79414d6163305798ef9411621f5b12b88216c18420e070f4385e042d1a08610576820741bee16c91de28292277cb29451cf885a341bb63de58bcd8281a5bcb2fb911b28281c528239f094f2c20042f4216a10bc04fb9611121fe30519834cc2c660b33053587bcc1136290505ce8367471cb260505244a3963f2a08551fb24839664820cc29fb2c200446ca0a6b0b19828cc1a4a33659d08837da46cb2fb907038216c3eb608b092b2c300411120c890f8e88114151a168d061a82bb45b4a2fb90535858cc15e60a490b64820742d0e1e870bcd8216c17360ddb0fad82d04159229450568834c2474b0a491ed2c29c43e112da5931282a3c464a2fb90535879ac2c660b33051987dcc100a347906fb8a294454b08010fd687c242e121e710b7885e02514b0d030fe287f3c14321e790b1c87eec10b60cba9592c7bd44e8a094c9192c27144a4a0df71a3c8bee24a4b0a2506578bee43f5a1ef10f3585c246c4b0b330fb949896528a38250fca8a7c42cbe161d04ce8d09668f20d2506fb4e096768a3bc506fb8d1e4173a0bad1c6285df44af13bc586028a7c41162165f046d8587414b6099d055d829ac12d616330b998362c3fd60cc30bbe8991414720caf04cc833941a9e0b51057c4e316133a0c1d0b0e8597c7e8b08b50b2687bd44e8b265106834ed16788a177d14a28b514104a0df696a2c30141162264505e2832ba528b1f1d05348e7c4103a0ddb0bcd85a1a4c8b08db12b88296c3cb22245855d828e2788b082506fb8301453e2165f0b0e8b5441339204585038381c2f36085b06ed87d6c73e208b1040283014151e0df71a3c89a145d0a163305b58dd4451092e8585b9820946109268584448d2146ea21f6b059987bcc520a0a489a42c330c1bd616331442c209472f13085844487eb47e0b17090494836726e0b0c010b1c828e412321e5905a048c16112a0c4507024b416149209110bc04941615422bf89c82c27b43f9129058fd68c41613da0b9c9082c7c742d1a3151040e4d8161a2217809302c7bb4740b1e1d0b894a8163ce62ff89902c200411120b6b0fb5823ac2c660b330459831cc3de61f3317fcc2f442fa20d1105888ad4257f30c01044487f8c2dc217610670837dc16821fa9041282e6c2f360d3b0bdd8281c77720a8f1a3c8bee478a20a2912bc8dd4416d61f6b0b1982ccc3d960deb0f798226c14920865044a8353c3dca08c306c185c4a4af33a411cbcc20042f3a0a3305b58330c2fd60b330b858376413b21ee904f485e0418b208dc9a3cc29ac12d616330b9982dac3fd63fb99ba88330a5f73168d057689ee63f5a0b9c9ddcc2144100a1e7904bc879942d312db98600832243e9a08cd066682b342cbe179f054f8dea473e22739054782144100a29f10bb0833844ae20b410b9882e6c3da2179b056485eec62a127398b9c8f0e4154216e106fb87ea4104a3e391a448dd4416d6163305b98c8e27c732a490f74837643e16173304798c8e63f5a1e710f844f0e61002179d14f8836543f2a0c0506a7837dc75b20d150b8a8f74415e61ef30b1982ccc1a16168b0fb58dd447d521ee90b6c837642f321f41046e87a0c10f13ad986008eba44ae2082510cc8fca42e821ee905a082e6c3f36179b042d834ec3cf60a07058382a6472b20d3106a682c7478a135598524821c43e1139598644820c43da20a8d0b4682b243daa16c904148896410c20dd8912cc22242f3a0d0b058585c2c2c660933059982bcc1b160b6b06758372c14923bf10b7285e64112a08dd05d287a0c3e7a1fcf051187e1243330c01044483224168634891ba8858fc147e17410f7482dac2ed61f6b0fff82d042c660933059985ffc1736168b0f6582e2c3de6172b06ff85e6c17ea1eff069d87f7c15fe0a99047f8377c3efe177f05bf835fc12fe1e7f0b3f831fc177e1ebf055f822fc63d20d31062887b4477e20ac9046c85b242dbe0a490f1f85b94167e0895067c832e43dbd31e984448784478a2087905148219414913ae98644830842da20ab504a68341c2f36175b04fd834c43f22)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf71ba8833f43dfa0b6b0b19829ac3dd60deb04618d5742f061f93052982e74175a23630bad8236c2f360a5b046382d1c4dc73f210bc987e8c17c532e391b188b8e11b62d6316f68296c1ab222449c71c7e741bb617db1c6185e6c14b608bb05c3858e414721e1910a048d8e10a2258c9eb1c318c17c52d638fce85d6c11b6179b052d8261c15762ba30bee4b98e4bea17129b31c5e6c3cb608c70ba38ef8264c71fcd05964898e10022fa30bce4b18e1b3a0a1d0b0e8c68a70c7179d06618230c107a17829fd1c20b42d592fa3847c85e3418fa08a10b9a4ae8e3c32163899d1c27e4189d23a38f9087ca27b470b7b0bbd85e6c10b608fb06638ea8263470deb1ca1858cc49e92ea3842d828ea6d470bad1d9187c547ba20af30b7987bcc13e61633049982ccc2e660deb0b5587dac3e560df51391ce7d419853b239e918d88a564732410bb182c5419853d239a9187bb4173935238535825ac2c6617330ff58313c13f22a0d06614d88e3fc638230535858cc16560aab0b8d837d468471f8d1211c28742e2538238ff182e741b3a0a1d0b0e85c4c193608b306f9827b45f0133c38f72833e2478708890ff187bb413da17131d068292253870c89042885e44173e0c6f05644db0e14be166f04cf87c7c658739f11e8848b0e179a08b09e61c5c7c193e1faf1261ce7c44c8138c386008376c2fb6179b052d822ec18b6278c93a1c36bc3fde0def132087bba4687171b0b894f50e7ba20d9c96a1c5a0c7f0535438fa0832424a870e050b824e50e1bd61feb0b1985ccc15e6096b1ee882e724c870bed198a4e90e13f20a6b14c6858cc3dca088b06c5878e419f138438b2a8e7c43dc6358d06ed4fe0e2dfa0ac297c1c5e74143a09d3043e8213257070c010fce8dc74745a226d05a082eb417361f9b062d8596c2f36085b052d8796c117617bb047d85c1c108e164704a387dec160e0a870bed8301c158e08870b1c828e47c420a190f0c826643cfa095906de825f41afa3d7d15018840e3e9a0ccd059887cc410a20c6f1cf84a80e19123dfd12018b1f41b5e300306f74900e191208ef0f2f8c00e7e4239f10498821442f220a790bfa82b243caa1ea90ba64f7f62f3a1fe304c68fdf43d8609c306e182f0c11de0b4f0557820bc73e208e506e2824c4128a08510f2587e7c2c660dab0b76825c412593f7d86a187c7458fa0daf1cf8824c43e6208511e3e4f5f619120d430f8e828dc7e4239f1049887cc410a21791053c85fd415921e550f5485d3478fb0a6d0be64b1f610263fbd0428824c42caa39f116d687b8a7f7b0c89040985fd4473a3cbd0f8982a4c2eca0c331cf887954102a082d14dec7aa419520dac90dec58cc16e53ebd8400822243fc20c670b7687ea44a5a0b9c915ec2dcc16113cbd86a18290c427a293d059282a9c3e2e178f0b17831bc13f208e50fd48b4f4143a3cad1908836725a7b298d1a9ec3674173a161d1d464a4f67e420ca30f71484f619120813132e8a8f4154e225d0b334a8f6191208131b4e8d77415a617930552826942f1e166f0637825e413f21ee51f76825341b9a1e11060e87ebc3f5235ac9aeec5e743fc6285d1aae89d7411ba20dd1f76825341b9a0c1d06ce829ac2c66171b0b8982a0c1186174304fc85bf4189d20dd8b278267c13f21683046149d763fc60b6b0fb5858cc16660a6b044d8ce726abb179d0f8a8f74411860cc30f79820f416661f6b046e49976191208130f8b8215c44bb17931cf88fbb41262171d1c2ec5e441591285d8ff1837ac3fd616330b9982bcc2e36096b1ee88ce76513a171291cec22243fc61e6d04b682db412de0d9f0b4e8e7c44a5a1e1104984da7611121fe3059285c943e4a0ca50b8b829bc73e2094d06e68b782513b0d9d05ce830741bda3aed04cf4dc7618020c89040987db411da0b9304a48d07411760cbb0bcd8216c173609bb0fdd82d041b221619049882e54643b0b390b3c4887616121f090b1085e02683b0c010fce858e414723e210b0c825641afa097d05a087e6c10b609db0543830241b592ded860085d6c11b6179b052d82e6c1576278c9f76c7e747eda3aed0f3e828e275db0c010fce8adb47eda1639051c858641afa0b410ba687e6c10b60b069fb6c350c1976356d042d8311c14852b6d8fce8f8842fba163910608261a6adb0c01045d832ec1576179b042d8296c17361fbb046d82d041b22161919c6489b618021f9d04098e8b416820b9b0bcd822ec2c8e09470b1c828e47c420a190f0c825f460220de316d6c2a4c194535ad8bce8ccb45e5a3cad0b19892b42d0608dd0bb587dac12660b3305c58322c69593cad84458362c695b1e390fbc492b611560a6b06f582c341b3a0c7505614bcb617ea0c0d05958ecb62c660deb04614ccb6133a252d053582fd42c660b2a9296c5e7414d6166b0b19824cc16d60cab046e85a0c2e193a2d86448204c1b2216190b1c832ec405a085b0552826943f7616789016c300411760abb0bcd8296c17360ddb046d8fe32479b0c5b04ad8296c1ab62f4c92e6c7c1c190e082d05564c7362e1a3b510b354fb362dc216ee9766c300416c216e1047087ebc193e1e9f043382d04699b0b9b062d8256c2f360a5b06ad8251c5e9b0ac70bc388d324e9b3241063682dac64220b9c91a6c7e74102630111f908318c3f4617e318a6c5f74164617929f26c7e7410260c8704c38231c3d5a17dd1f9087e8c3c3217930b1c82c8c2d7617e31026c796c2e8d3f8d85a08e7c41b22093093c6c9f4416813b8d85a082c642fb9338d86bc82e5412613d8d8b7082e5a5b1b09870bee4d6362f36094692c6ce7c41261398d8b2a85f8a531b1fe30535825ac2c6617330b8d87fac7be93a8d844487f8c1bda0bed1d4a4f2362f3a0aab05b58a7d41b19388d842d87eea511b08010b288fbd42f021fa10be84dc3614a617129386c2a7c179a3f749586c29ac12d616330b9987fac5419350d85de8274a4a1b0c150fe44e4362f3a1fe3041e8260c11ba17130bde8287410993a0d84f2833e2541b0b2b055582dac1bea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b0bcd8296c2f760dbb056382ce42f260c4304bc496ee3fca17929cddc7f8c2e2617830b8d858cc3dd52ebb8f66833d26d771f9d040982c0c2e061f030441833741126270c9a5dccc6c2e2524bb8499827ac2f0528bb844487f8c14a61e53056187fac6346173305e5825ac6a3608949e9dcfc6c11112d3b9e75820026a77171b044487f8c173a0d9d191d85c4c49ea172906298bc6c4aa21762991dc7f8c2da60cc31e6882d8a687731050524490ee5d021ef49c1dc273410a21730981dc342c13b1203b840085e743fc60a5316ed879a43f6e0dd90b898cc6c1a152ddb8ff18f36c13b20d0b0b85858cc16660af30b8d879ac2e2609ed04448a1042e523a6a9e6dc8c6c2f3a0d3d0400822245b362c5b052482fb41b92365b0bc187ba46ab6172116a582424437a0cca9aadc20042f020a330f19858cc12660b7306b988a6a6cb71eeb04f5858cc12660973066585dcc43352c5b840082bcc2de61ef30b19824cc16660b7306b982b2c1a662d4b0bc0837044535239b8bce8ef443fc52d9b844485ca43c521fad14cdc5c2473560d9c90cdc222414922d4b06e488a6a4d37179b042d8231c19f63aa0914dc2424148a0bf0964dc7cc43dea3a511cf84e26e10020889055885ac412113f1b8b94824725e371fe306e585fac112a165305614cc6e2c66171a918dcae2c1bb13d1b8b7482e943e09351b8b94836724a370d0b0f6587bac1bd60dd9044a82b0c2d721782930dc33941a893a1b8b16835c43fa9321b857985bcc2c6609330535821ac123a0d9c940dc200411120a330f25820ac1a8a092906f8836742f021f350f35837541666092b0b3a4e7ae3e4617dc94f5c20042fa20bd10b288d8125dd72acb0bee4dbae173217809375c34842f013aeb8b7282d3a55d716ed04ea8a0ac17393ceb85d08a62a59d730cb1c714d3ae3f52326b1b358ddac5482163305798a4145081376b8535859ac12d60d6b0b19824cc2e6608b30579827ac3fd617cb142082b0c112a08650bc14d9ae2c3a2d511d35c7eb41b392a6b8bcd826ea64d72c2b1a35892ac15e627aa9a35c58744956080b041582aac7d960b4e9fd5c5c842f012fab849985dca6f570b3904bc49eae405628409dd5c7ea451552bab8b1982bca675720cb174048eae5566179c9ed5c5bb45b5709d50f164d6ae161225ab85ce8e6ae52a21f7294d5c35843e1131ab868487c24178a0bf09755c238416c20b409355c2714124a0bd71955c31c42e0922ab8600833842ec20b409a55c2f145e5524ab8b19829ac4b9528ab90a58972a61571fe3055585c6c68452f2b8400822242f3a096905b4830dc2d6e0a49067287bc43c89252b8b198d00272570af30b7987bcc2c66093305998312c12960d3316e585e042ce20de906424b0ae10da342b8b768972c13aa282b8b358af2c2c59202b85f68ff2e3f5a0a711482824b42cd62bcb849982eaa67972dcb0bc048f2e4ce609fa9ee5c376c15912dcb8fcc827c4168925cb8b7689ee273971ef106a24a72e18020ae10fb082d027d9716e505a88f62c2e6a084c9d65c908c3fc52acb840987d1c2d8e28729e65c7ba41bd216649a65c371449970ba5044a4e32e409609d29465c5994112930cb9e4087e724197081304c382e1c2f360a5b04a382b1c7e42254b0bc94f52e17360b4096a5c7e6417320de492a5c7e8c13c5394b8ffd8356c3d75314b85ce8852e12d617330ff58230a6c973ac119204992e1002179d06aa85d541219224b844487f8c2e4a1f25044a4912e12461fa504424a12e3f4a17049825c298c4b21204b8f228368a7f1716631e054be2e4f160cba9bc5c351c4f17085b04bd4ee2e1b4609d295c5c5c2c67170b330bf58330a7b17080106a888e8c1099258b86ce828746a79298b853085e0263173c9506ec4862e3f3a08bb1e0585e6c18c62d8c9d45c25f42fb92a8b8fce8376c2fb6083b0bcd8296c1ab6094705c385b1c51e5208b8bce823742ffa0b6b0b1982baa76170d2517664ac2e1a4a23cc9985c5dec3d89230b847282be27a1716e10b9b4b42e2f361f0706438fe8a72170c011e058c0442c720a390b0c832841681260b84c38fc4c2f360c3304a382f8a781708bb1b3185aea68170801044485e7414d6166b04b58a6342c6609330b998287414660af3055582dac2e36099b0bf9859cc3fd608c3041e8e43411ba3c8d0b28825447dea0bbd060685e04149217d104e9823044a1928f38bee8fc847ac520f38fce85d6c11b6179b052d8261c118e0b471a2848dce101a3bb29eb9c29ac74e60b9c9ab9c30043f3a328104fa87bd42fba0c3504da82d026ce70a1906bc499ce2f360c869d39c5e743fc61eeb06f58230c107a3ad29a39c318c2fb924738b5a85f7270e7204d0bfd4a1ce2f263f210bd182f8a7f671f8d06c682c842e6927b394468b03277670c890bce8204c72662ad30552826942f1e369311598dd442eee22e3042882cc4179a1faf1559c5bf411fa08dc9159c5e743fc60b6b0b19829ac3dd60deb04618320c107a1783052982e7410a209790fdd8216c3eb60b3105e6821b43f5d393386448204c2eda0ced04a78da4c6fa609f705fe8dd44193e0b6b0b19837ac11860c83042889f4c179a1f5b0b468216c1c0d37d3917189f4e2f3a1fe3042882cc4179a0c9f0b7e823f410da08dd05b5858cc14d61eeb06f582e7411863ad3852985e0a55a7231316098cb8c6ea61e771ba882dac3ed616330599829ac3de63dd11d3a4dd4e111236931c29858cc15e6088b06c5820ac16560aab0f1c837d444c60b510524827b43f5a39951ca1859ac118609330641827ac77261f931c314e14e2f3a1eeb06f58230c1906083d0bc187e4c7727085111b182f342eb61f5b0bcd8216c137608070fdd8381c3d0e0b390ffa884126d27179d0f0a8f74415e616f304f9858cc1266173306f582e2c1516355d0f1c8f7827e27081304c382e1c2f360a5b04a382b1c4dc523138bce85bf411fa08dd05b587dac2c660b33053587bac1bd61ef31ee887f8c118617830529821b417392c138ff18204c65c6) (ReplayFast.packedGroup 6 0x30af844487f8c685e2e2f05ce8367417921ed3050e822543d960bcb0b1985ccc2f660d8b0b3987de419a20dd09717c59ac12d609330b9985fcc3d1609eb0ff58ad1c739d342f8444830542f9209c905ce8e50c6b560a6b0f35858cc166609730f2585bac17e209450f518973e2ffa0cc29ce7c230c2f06171105f6896527d9f2a6b059c4bb3e4d9e29049b67cfecc100126cf85358933c2c660a3314f248b3e10da1e6114a74b33e18da324118434933e100208890535879ac12d61633059985ccc14661f730b3985f44491e09110f6485e04124209089ca7c9c3c529f088905ce8f3d417921f730be882ccc14e53a4f844487f8c3e123cf506e482724119a22369227c20947135384f8bf38d3345395304f85e287f143e9d3f8f840085c243e120921137d4ee3e3fc60a1d0b898594c11853d8f924785c246c4a0a7292c7cd3344555398f8fd48cadc17fa169f0fd382bbc166e0d971ba882dac11d61633045982dcc3e66388e9247c5b3417a1388f84128dc3c611f0a710fd687c227e1f0889054e8d3d26e1f22a51e4b49c3e14d6096b0b1985ccc146616731687c222417a217d116c382f244b55310f9f2388eaa421f08890535879ac12d61633059985ccc12e61f730b3985f443d9231aa9207c20041112179d103b879a412d20d69061b83404110229770535859ac3cd6096b0b19824cc1666173304b982bcc3c96082b0b0d85c6c13360db30f4587dcc1256167305e885f4441ee0a8905388c6aa41ef08890ff18292469560b290694825441b461f350b3a827543d22324704e985c4a52ef08890ff183674520a24351d3a858cc18e60bd10594829242de6321b049987b4c3f660b8b0fbc8334240ef08890ff18a95c1712091311d582dac2ed608eb0b19824cc11660c730535821ac3e660d9d12e58247453d63d72935bc27b47f953ab78bee8aade12b21fd8995bc92dc18ee08ef056f8a55c17ed24b79f9b87f1c154e176714ab8289a7e6f2b370b34828dc176e2957066b4acde786e0a9f0b9b8ec2c19ed2d3785b587dac11d616330599822cc16e61ef30f998ebea6c6f08890ff18be041b9209c9111bc995c3d393c37856685bf411fa086d10ab88f5c13ce1f1704ab85f9c468e09c50fe28825c45ce1e1691ebc835c65ae0b250b1b87abc1ade23ab104b8349416d622e70b198233c3d961fc511254cb5e1002179d186b8355416aa16751c6bc58ac660e092a986bcbd5c475520d785bb8ca5c5eaf0b6b0fb58b69c2c660b33053587bcc11360b9d044487f8c520a38e494abc825c1a4a34cc90abc5fbc113e2c4111a888eaa4caf08950f698247254af0889160688eac16d6176b0fb5823ac640a1633049982ccc11660c73053587bac1bd6086b0f7987ccc2fa227b314cb82ca42f5a0d9c94cbc22243fc60a4905e485c44133a091d04618304c2f053297867b87ddc47553c978f7e833f417fa169f0fd382cdc1b2e387a904bcbaac18013f1785668d45c3d3d37178bc282e143f620ae90f848376411e617330f854d45e1bc609470bcd82e6c455531178b848f3d412520a48970bc7b346c2f08b50f7a4985e186a23549d0bc7e74130e08c71f908e39c2e8e1e5b0bfd827d43dea083512394805e19121f9d0631835641afa09590556826b415520c089ef3c30043f3a36e71a738fc84186608c71f8985e6c117632669b73c30043f3a09471f3385d1a65cf1ebd0bee48b9e18b62d9115b34b39e7e4228e69a73c5f8c51f638e794b387e7251cf081305f185f8c3f4617230bc94dd9e17c61fa31db3c318c62992b678fce82e6c12b6179b06ad8251c2f0e32870bf14a59e17c617e306318e7aa7ccf179b0f2d8261c2d7632669d33cca044cf61ef49933c58e468220a389e33c2d444e452c678600832243f3a08d5066a85e9c132e16ef04f7823dc2dea0c0505e68ce0413f61f9112484b69e16d61f6b0b1982ccc14d61ef31ea14869e1112179d0ff18367414d6166b04b5858cc126617330579826ac13360db30bf987a2c3f960bab050d87fac3f9a3fc717138d31c11ba08c306c185c4c1a462cc704f28292413da3a1b1dc34b89e1002179d0ff18305418ca08650b898b31c4116083d061e858f4147a17b91860834b27f8f0a6b0b198222c2e36099b1123824e2678f08890bce87f8c174a34c7046e8230c1b06171316638285413ca0ae505248381413da0b710b8287ae43f912cc79a8685e72698f179d041e858f4177128c79b5d85e7a618f08010bce879a41ad20d01126049d1e4c820cb69da3c360c12a52b47843282c441b7123478400822242f3a098106c082ac42d6208dd05848f91e437a0b6a9723cba8c185136478bcd8796c173616bb1b824c91e1b0635f49123c5e74688e1fe29623ce7c46901344784618360c107a1713046e87b946a193f8785b58be1e2c663d729bc3c37ac786a1fea9dc3c20042e5a1fc904e087f527b0f394306614b61e10020889048887b242f02092106844861e10260b7b04638fe441589268784ba824f415852a879ebd858e2650f17230f918bbaa790f1fc504128245c3fce1e6506818c41a610f3a411a9d4821e5aa23a41121a4bc1e3ee63afa9b83c2ccc3ee61f089d83c2dcc3ee633078b1988c1e16661e6b121a4b41e3fc6171b1e5687b942e252907850c83612620f1f9d05e287f14104a0b17048b87f9c14320d850f3d825ec1af6179b042d8296c137609870463832ec19f60d47043d8fc8442a21fd904ac85f7416721f230b3c87b8c14623efa98fdc5f743e461ee29f7dc7d143ca92efb8ff18304c517526fb8b6085e0275f70889115288e9265f70a71052448bee173a0d9d0f76827b449f73a41198a4e3ee2fba28fb8b918fc4a61f7321b0524483ee3d7a3a8a9fbdc37ac3fd639430b1985ccc3dda09ed04b589b527af70d1904ac85f726af708010444837ac103616330459828cc15e62a049b3dc29ac1b39267b86be85f7274f70ab50b688a60264f71ed10f98489ee16d6163306394b1ee14921e530b948225270f7179d05778be045e2a08dc9fddc204c1736)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34d1044a5d586130e0b8732b0c5e6c14b6175b0bed8930ad2c34aa10bbe98982e2c30bcd30b054586104a16d8b0b0c3004180a16e11f208261c170e17870bcd8296c1ab6175b0bed8256c73e2726184588f604ef41626196a88a41284c30d030ff35f1861a061626ae30c3004100a08b10f988364415a20b40a230c2f3419ea09fb05fd85e6c14b60ddb046d8cb0a80c3175b04a38f4442caa09e2a7d0c22c4ef430b9105a055e8610a23d1105ca859e2f7430c8917408261c170e179b052d85d6c2fb62c9b0f6882b22db43434106445368618021f9d0f7a827ec17f617fb0ffd85e6c14b61e5b06ad8376c2e7608c7046d85d1c3d7639f11f9087cc414720be30650825f42eb14aa1be10827141002179d3590831b4c9421e6904b487edc427e58a0b250c5e743fc6241f2da0562861002179d0f3482da41a020881066b8789417ae0c710bd285c1414960933055985dcc2cd62b3eb590d888486420d25066b9eb02c6430d2504fb50c8644be08010bce879a412d20b6906ae824942c4a0bd70feb85e944d560c4b0525858cc12661e4b0b0d82c2c1396166b056c8225415ca24f504d182e741c120b44b910c5894115d52218b12858bac443179d120f87f8af843179d0ff19ce04178a241f24105508618021f9d10a8828e4b0431e190b0c8e0429043514139a09eb02a0431f9d06a183734737e08b504fd87fec2f360d5b06838291c3d76164d051c879f4128573c18bce82b94143a214b1663820f441156dc1930b827d29b831f9d04fd85fec3ff6179b0f2d8356c3db61f0706438261c118e17470f5d820b47e422151051c8805c65ce17e2a360c22d4c9817ac1948288b5414d6166b0f35858cc12660b330579826ac175616b30fb987f34f80164c1864487e7410260d4306e68e6fc13f6179b06ed87c1c190e0a473fc082b24105a0b1d0556859f41ba60942ada0cf55418da37bf191f5cd0610020d01044091502868309fb05fd85e6c14b60ddb046d82b2473e2327aa2a0ca4143cd60b330b5987dcc1ac2308ea8a0c20042f3a225f0f34825a41a02165d1482829ac2cd61e6b0b19824cc166609ab0bf987f2c1756170b0fe685b641bfa1fe30fd6827b414e2092d0f1687f5451560e0d042987f242f4a5d00a020ce7c470757f8186448376c1a0e0ac9058e87b44169967818fce8204c2f861fc306f15ae06163a1e4ca5c0c5fa42f017381acc091604ab024d81112f9b602bb031faf2c005b606d9021fe2a6c0c897c6cfe3abeaac0c28dc3d6e4700a2c0c23bc11be4700acc0c5e743fc60bad394083094483e08010bce91a041bfa225f0f34825a443de16d8a340c2004757e37bf0680822045f7d72818ff195c043eb20a6d0b4f82cdcd9032905116a8de1c14d6166b0f35858cc12660b330579826ac175616b30fb987f344d6e7c010fe28937cba015701853685a7c7bbd47018ff18e0fc3c260c131b3f8cbfcbc021fc52e8050c062fee0df710ff574062f3a1fad04f6829c4520a0a6b0b35858cc126609ab05d58286c3f9a26b70f1682cf41a455e019482829ac2cd61e6b0b19824cc16660a330579826ac175616b30fb987f3468f27c01840087eb413da0a711d7d8d6ac3c5a0ac13c00c58841ac158018697833dc2e6e16ef043382e5c153e1e9f1766897fa6fff1f9d040985c0c3e060df70b2f85b841b9a3f449affcf6345d9925ff8b318d3344c163c0b17ef487fe15ae08f70ff38589c4b1d26ff9d0b899443de92aff86b982fc265ff08010b348209c1bce093705db821dc11021fd7059b8d3342cc63c0b130588aac5fbe0cd704128a41414d61e6b0b1982ccc12e61f7305f8829c43f5a0b089b3fc20042f3a0c6d06128defc3cd209690680822045f7e0dfd0b6c8c8ec2e16295106ce4befe667e29049bdfc22243fc63d5506ce82e74610e1ed30be48c90449a208949cdfc37346c2d29bf84fd87fec2f360d5b05cd8261c3d762fde9d5fc31b4184a31a31c5f8c8fc14d6163305b588392717f0801068082204667e0b9d127a858cc19660b73159fc358479e9333f8535879ac2c660b3304b985acc3ee60bf106b085c22427f0dfd0b6c8342c2e1616330599879ac6a75323f8ff1831b4184a0b9d166785fb457a1383f8bce87f8c483e25de901fc300461be1f9c97efc30043f3a0c0510a88af7e147209590f2c8ee327bbf0b37192f4b77e104a1fc504bb4977e3fc61fad04f6829c4520a37870535859ac2c66093304d585c6c17561fcd0b89824b449bf085304614e37e128e36470ba34c37e11aa0cd50b77824bc7d9a16f50b31827ec6cc617fa91afc5c6c1136163305998312c1096254294afc36543f09315f8ff185c4c2e36089b0b1982ccc3ed6375115204c97e19ee225f9a3c8a41278bf090906228225268bf281f050a83094104a2a9f17cf4817e193e0d0304fb4be7e1002179d1f0f825a41ad2165d06ae8cabc13ad2d9f8fce8377417ba1f67130f4a67e3f3a1f231c7d4867e18021f9d0bb487da4106e3f8b061c4aa7e10da1e611a8f48a7e125609749e4fc32241bb61e3b04d482b22713f0c8906ed82dec15920be50f624bc7e117616bb0bcd8796c118e1747118fcfc843dc53d1f85cd85e6c16b5351f948282004743e088110874c47e170a378b06f14f87e520a1fad1d0f4d87e172a1f84930fc355c518d3a1f8535825ac2c6617330519859cc53ca2d0e920fc7b0c1b8626b6940fc20042f3a2ecf0b34879a412d20d6905b48379c146e1fb7043b822042cba0d5d1b778598415b221ef8b8582ccc3cd629049b77c335c4d5e1fad18d18e2bc11120cc3046185df456de0b9d05e485f242fda0bed127a8e6ec2c66168b06dc4adbe3fc60a6b0b35879ac1ad6210f0b19824cc166608b305508586c2e361e8b052587dcc2dd6091b0be585c4c568e17fd05328214c2dae08950f828358c3ff20bd705d1859143c4a0a190f3282114161216390fd8822ec1976179b042d859ec12f60905148349abe3fc60c130fd6892ba655f1f7906c5858cc15d60deb12e7492be615e38af8f308843c459d) (ReplayFast.packedGroup 6 0xd30b524dc5843c4a7249851c92d442c71624985cd9958418b57c4985359d4442c660a331e4a5d12611121ecb06e5858cc16660a33057987dcc792a2ed4a824d2d4414716049857987bcc2c660b3305b9834cc792a1f08abc4c32d415e967898b4587a2c2c660933051982bcc2ee64588a9c4c29242dca0894a1c4c2ccc2c957d8986f585fac2c660b33051982bcc3ee645899e4a8ebeaf3131f4306f5972242fd549898bad88b8c2f3609871865506263e821e90bf44c20041112179d0f408378417c208dd113d83742f5131fe3060987b4c9ac23314b944c24cc55fd52899ca794a42c513169f0b7082fdaf913086d186b572262c660b3305199d226792a7bd0aa44cf904644229caa244c7d34199a0acd0437985842f5d708986818c32c170e0a5b0bed93c22be1366093b8493c2673e22de0bb84c7ed43f5231412d8451c2616661e6b12e556c26a2a208cf0fe28892ca6131ecb04e58372c2c6609330599828cc149616b30fb9820043f5a097134f885c14161229e506609e00282130813178f85c8c2f2617e50f2a85a1419896609860087e741bb617db0bcd8296c11760c5b05c38af7c2c717c098fce858e414723705068c8256454416409859c8316c14b60dbaac04c22ec5e3e179b38385c026d3e208cf18658261c2f3617bb2bf8821443cca3672abf8c283c3d063d6105c75efc62e7208510bc187f74c7e20bc5051758fc63f3a69f104678799414320d790bdd87eec2f36085b04c3832ec756d69f18fe2825c444961f091b128372a83e356b114e58dc1471be08bb1e0585e6c10c60a633838962c2b5e3311704445abc63f5a69b0a578c5dc4168172f185bd85dec2f36085b04a392ec2b9e3179d0fce8320c15060d79046e87c649ae178f1842d87d6ab1e3175b046d85e6c14b6098705fd890ea81e36da13dd087bd2bee317c30fe18278a9ee30c011b8083222aee30ddb35b885e6c1b22175b04585adc618020ddb0bed85e6c14b6175b062d87cc42da20b40a6b8c36f42fb9757186c98b67aaae30bcd32b8df9c47a2239f106ed85f6c2f360a5b04fd8316c170e4670bf38c5d6c11b6179b052d82e6c130e0bfb2338cba046ae57a7186ec969c613b20be906f48be42e4e30c890bad87d6c2f36085b06ed87eec58420ac8ba38ced9c17c554718685858cc5a0d44718fa7827a43dd22f90b438c20142f221678b838c7e7410260987046385f7411461792b7d8c376c2fb6083b0bcd8296c1ab6094705c385b1ca7614bb186c38331ca7632e81167358ec610b6330aa1d8c5c6416817db18bdd87eec2f36085b06ed87d6c808165b18b4887f228b630c0105a08f47c3dc169b1840085e74bd621e6904b48ae2c3db17eb185f2826a2bd6364b123585bac6192a17450bc25dac65aa22c40ab58c256c64a222e6a358d52c4f9620825112587b2c1b9616330599828ccf7a17cb184128d1e4173a0d9d177d893eaa96334791620592c6111216890f44902c2b163098704638ba0457c170b184f18378c186633aaa058c27b47b0d7f319a5d829aabe63179d0f35825ac16661733049587fac4d0d7b318bce87f8c16ba175d0b6187b0c13860dc305e18344c16260ae705ab87d5c18ee08ef068f8237c15be0c5d0f2e8284c3c264ad12fe8900c4104a463126e88d17c10da6960a318c200411120a49057987bcccda2163305998946c16e60d0b0ba587b2c1bd60d331d408376413b208951e65859942f020b050b908242280631fad04129df42bfa32d751e4a5bf463da2179b1e4f5df46fba2163305198ce2cf7a308010fb985c2c3e12170906ec827641b823faabee8c222416e60a6b1f8253746100251d10599834cc3ee6170b0f8485c2413b208711fd55474611120dcb0f3585fac173a0ac30be4880ec112956d19a2f92a82cda30af30b198342c1bb22c5b04ec52b46caa20bf6b968c222414660d330b1982ccc14d61ef31a1d533462c720a39107d82f8ac9a326413ab090e442eb622e30b1c828e42f36168f05a78266417362fdf05578239496a2082f05d283714112a3c1104a252d46180234110fce54d4611121e4b04a5858cc12660a6b0b798d0eaeaa308010f1087cd2caa34a9104e282f143f8a0aaf041787eb482a15151853688b9c7bcd415186448204cb7220a290b3192144180a209705cd8316c12b6179b052d8356c11f609470bed82b1c2f0e39f105648fc84619609650f71879542e4617e50bc952146180a47910f2f93e44cfc2169f23709be4697221f9ca7c8c340c6196169f3ab091b828f23161d16a883672b7230889135b98f829723756121c8885447af60a38a1c8c22ec1576179b052d8376c11b624c2aac8c322410260b9b062d8256c2f360a5b06ad823ec128e17db056385e1c159239f11f908c32c17ca1ee33d48c795410c60d650bc952a464d6e0d253b8854a4611125891052482bcc3de616330599831cc16e60d330be88fe3c491d5891844497c441b3a299b04b5858a42e661673124757c461112092905948f63aee230c05247090f84c2220aa10b7085a7c10da691104c682224ea220d9d187d8222412525c10ba88c29ac3cd616330599828cc15e62f06b488c22243cbe34eb3d7098f82c2231fad044494f8497c2098d260899f842d3e5c11049485bc41b3a0a6b0f35858cc1666082b049587cd43ce95c118b849b04667161f72a608c2224cfc2169f25708368414661e330b19824cc16e6162b0535830ac173a0d9d0f9a824a414ea0c2d058459f8614da0dcd045a8e6fc537e4da0a5f0c797c75d634eaa9f0c2224c7c325d1052450f861a0630cb0b4f8261c170e1787043685e6c14b60d5b0bad85f6c12b620971d208322414660af3059582aac50820a2905649cb848dc3342b0fcf5eb86111217290f148a66a95c32c6104005cb861002088904069d5843f220df50f2f824c42c3a34eb0628878a4171a299b0f108d18291c308551cf88376c2fb6179b052d822ec18b60b87104b8c32c5fbe0a39055782664169e08e504a28e9043c9563618bed8296c18b60b87104b8b3aa9ac3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f090b84825c414e20acf1a0097de43c4a1ef10f779db243c5d40f985fc837f419855f798b7683434121a0b83064855de611121fe305ce83674e2f21f090b8496bc41252321b0b69828b41ac55d79840085e7494f20d9d3b1c9a96412d20b690440945e42e1271799f3a82dcaa2f30889049482224520a0a490b799ca243fc616f3190d824cc2da61ed304a58251294f308010bce829ac3cd61633059982bcc1b160b6b0fb987c242e12507904b4835a4c39168798444824a42c52084ca83cc5e74648240a90ba185d8cad521e3d0b5182372af730c89040991ae42d4a1ea50f538325c146e0daf05d782dbc19de7da9352c85ddcec7216e10692879ac16661f730b8482bc4c272162f0b3182b1416f6177b0bcd8216c11761f9b06c38bf7a8d7308010bce9f8e43eb20c050b7092ce412aa0b550baa82e9c3d2e1fef050f8247c14ba095d2d9c829ac3cd61633059985ecc15561f730b7585c242ffa0cc304fc9c0e42f1a0def3d9cc373486b15b39a32c8e9d41bdd4b398bce938e4104e0de7049b87adc176e08770b2e83574f2727639232c832daf2731e6b059985bac2ffa71398661944e613f209d6b09cc7bc413e24f68bf1cda564c0721f77271cdd2a4d4b1763985ce836742c3a0a1d127a858cc16e617092d7885bcc13e60df33e94824cc2e6608b30fd985aac3e560c9b27945e0e62f3a168331548be0c11b97039840082484cd9160398400822242f3a0bf93ed48230c12aa0b550baa82e9c3d2e1fef050f8247c190272d906f78e9d414d61e6b24ec858cc16660973055587dcc2f1a17090b1482fc293b30a6b0f35835ac2c660b33045985ecc1556171b0fb985f2c2f1a0d8d1dc785c24112a08e533645cb661b9a78d92e6c88aaa85b309ed0538878b2b9b30a6d1a6682494159e4ce904b88dc1c3cd578d9a1ac829543f2a08050fc78243c17061eef05368e6fc13f617fb0bcd8796c742e1747056782f8c2dd21663056c836643c5d63598f728225286b30c01045a829b4737e58f12078827ec14d2179b1d3d9bca411616959840085e743cd20969066b82fe415b17e59868585c2c3e161633059985ccc15e67f48a32cc3494180a16e133f05a96618021f9d3ed495a64d0b217690fb482b5c7a160ab706928340c14da0c051cdf8e52c2fb168598bce87e748d321ea7064b82ebc16de0cef0bbb859bc1a4a0d030536830142dc20dcd1cdf827ec2ff61ffb14df85e6c3cb60d5b05cd85cec130e17470f5d950842c720a390707837e4198608c3041e8822c1b7a17590bee8e9ec3d7a398cab4cc5e74d2d21fe2a34cdbc643df21f9506618230c2efa42990602827da853308050602859dc2fee0df7047b85bdc17060dcd045a829b4b0320af70f7a827ec2f3675111d0b933a412ed6f198600832243f3a4519046a833542f4e0997060f823dc7d9a0bef0681829b41b9a16f536d09d4442c920a6912e58b19a8a330c010644913a4b4320db10bd887f9c84c20c571ec6829b4116a39bf04fd85e6cea220c871ea883672b43340190bfb837dc2c4e16f706e6822d414da70192c0c963c481e20a6913209d4444b960af6ac0cd0c04d03309252e74825dae033177d0661827e43ced4019868183004191216e12f7494fa410220c110fb38799c1b9a0a6d045a963c4166153e98fce8204ca5d20b030b8187c0c2cbe0dcd0536822d453e22b251bff85e7c18a20c1d06a78367413f26ce91d2157ba63f3a08130be187f0c12be0d2505368378c70e639beb574d8924872273a9352454ba61a4a515133f08373cb9d3751126745b3a6170608c2a674c90d412e2163305b987c2289d30c89040987db419da0b5f0b498297c13ee6321102f829b42dc25020a7b4c200411120a6b0f35858cc16660a33057987dcc6ab21780a9b4c5bbc3d3e0a9f0b9b82cdc3f5e0b97064f8219c3e3e7da9067b830148cd16969b6d4829ac2c660b6b0b8d8c904815217430bb1878f410a608dd0b5185c4a8cd30801040983494ea2224351f728972c1b3a16330b8f82dccfba21f090b8496bc412e21e71190d87b3c2f020ad304f8834bc2cc673a918659db24412e0b9b062d85e6c14b6094705638fc84d75317930b9187b8ae75317873ab08356c12b62096bed4dfca4a9522da6b6d4c2e741b3a43290ff1946a4b5e20b730b1982dac49ea16d32054546a63fc61ef3190d82ccc2da61f6b205453aa63c362bab37a455aa63fc60a6b0f35858cc1666171b048d85c4c10a62b22b154c7f8c4b1609833f98572a6101a236306288ec8ae95375111d3a552a617f27f291a3c82dac3ed61633059982dcc3de65af0b054c5fe4a51140a9992082d8afe530bf91ba89abc2de5309911ea553ca610021fe3050e8962c2e260df5052985e341186092104fc85fe42ea14329bee482222fa5308010bce87f8c15e616f306f9858cc126608b305b9829ac18560c9b0b8482e743e421735059a85ef4143a370d0ba1558a610024fc9057985bcc3de61633049982ccc16e6162b0535830ac1a661f090b8496b24173a7029186b9e0a612ea1e7505e087c842f017029840085e7411020d5d1d3a87cd4185a1674a7e4c20042f3a70c92d649eb2412d20d692ae494f24c79173c985fc92522a7933b071ed258f2611120a493ee4df744125216330b8488c1c3ee555c986ce8a66c14d61e6b0b1982ccc1b161f730f849872614e2088905249eb842c5216f904eb5db26180a6f90ab64c5fe4481d66c98444858a42ea17ac9a96492322b59308010bce8355416aa1674a964c5e743fc630d704ba8330c2e860df9049e9d444173a5af105068294c49761772a464dd4441b3970c98495834ac166617333fa4c79ac11e65648b7a4c246c16360b330459879ac19e65648bda4c25c416115b498bed8e38c14b60b871f2054d2645562a5112c750d265a766948bea4c28143c895d499c1d821443da20b3927b88c54416ca6871042185a62d2930acd24a4c2ff4d5e1714986f585fac3fd61633059985ccc15e61f7304b595926b5e20d9cb324c336410c20a910bdc569263c22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0105cd8341c53515ad58b6887932d5ab09fb05fd85e6c14b60b9b06ed8236c81a95cd585e6830d41722465504585535613222420b26ac28843e5144d5860087e74176a0db51d10523563f5a5554b86ad37044bfe6dc126d050356191208b12e308e172deab09870f5d9dd5618021f9d051c960842c717b55be308219ab6ab0af505fd9b68414b60a690fc88908286ab465904cf5f55614da6a54aeaad2624a22a636113208db0aaaab3f7b06615955610020a2104685e556179a6a54acaac20041ba2418905e85c55661962b0aa8aac5bb4c2ab2d5105ce505562c660a332570579562f5a2d51117d539563f3a0c8d0b46832f414694655846d8fa0419e95a558bbe8e63ad4ab080532b8529562f361e5b0ba3962c2c4ab0d330fb591152f8ab0c651da3571561b06214ab62ac7fac72a22c62ba2ac590c11195455851982dac88ab37512dca5e1564b962f87121a5a15618da32410fbe82bf41b3a1f6b11cd82ccc3de67994a7cac2a84731e0bad2ff259e56102609933ab85ee56e75230caadcacf254d5e16b958f1b8867a972b09f7064f8301489d16395bab88204a872b0a210fa85f65617160af8aecac22248b2a5388a6cac3744eb2b09b90461556563dea2d0b04fd51656765a0af2bccac22243c3a5f04b4cac22243fc660a914f2828cc1a661633059987b2c14d61ef3044d82e741b3a72950b898787468be0a48b94ac22243fc617ed163d50a561002179d05c0879a412d20d6905b48209c10ee0d01044098454e2726095060295c52c12b09c50512878943fae0bd71a5585e94655557158ff19e454182641150b6b944e413a2451531b08e7c4bfca298d0550821d43e6e0df51171836344e8d451586b097f92f22b1fe30b89944e413ae71158f7287de2a22b63611cf8584562efa7138a08ac37e4648d7e15844485e743fc60a330f19834cc2c6609330599858ac14d61eeb06f5830ac3de6089b05ce836742e860a530b8987874143a0a4905f685e0c10ba093d3aa8829d2a02b08010bce8355416aa0a74aff2d5c14138a0b15050a82454104a0c250fe282f14804a0b9d06ce82bb4183a6de50bbe8821abbcb0ded13215b7963f3a081320f28377417ba099306c987d9c1aae0bb7050f959944b9628c6a0f2dd3942eee0ad70bfb823dc3fce16270fbb827dc12ee5665067b829b474ea25cb0b7b82bdc4b1e08b50f6689bfa99cb26511d0b5d396a1ca1e37069b836dc14ee56650b9b829b47a16219ea872c3004191245650f208250410221611046482e9c2dce08a70b319599410ce0a6d1bc38e9d44b9608c30f338299c190608b50f66897347bca168ca2b2c3224102673a5066482a942d4a1ea5064b836bc175e0cef0b178333cccca5665b8129a292cccb179d0fce87ebc2cc60a6d3bd287c8c6f0e3a75121a8972c198608c30b37858cc18de083d045a82bac3d9a17fd12e6836f42f3617dd04fd85e1c3dea0d5b04ad8a72aef4b311f06f18251c2f360b9b05bd8261c96a20cc4b9d2c2744180a5b2533929d694d14a1e9f064f9e692eb4b0de70f4b8821c61ae0b96bcd2c5e743f3a68a50f67834bc2cc620871bc38e9d4486a25cb39128230c3e3e16330b8f9f024107a0aeb39d48825c2ffa0b9b062d836f42f360a5b0bee8251c158e1f23118f51296699a25ff1ef38c13ad14b3787121a8972c520a0cc30b19826cc2d16162b1eb996b24618e30d6b392c2554126e48250b7756c963f6a16e13c9290c94183e0b1f2dc250c96ea4a16af06178e37c9a4b0a6d33c05d496ca4a3a75227459496d44a0a6d12ff5e49618020c8906a0836c417621749046b90496162e09172f12c7e7414da166339788f02c4c162a870b625e89614da258ead12d289411116a25a8a88c13a944b0a892b685c8962f3a1f9d045d8bc7c2f361f2304c38de1c486a17dd0461858cc1b7a083d057585ff2904b30d710435c09645f608fd0b7e95b22804b179d0535879ac12d61633059985ccc15e60d8b059582aac16d6099b049585bac3fd60cc3046185df4107a65c504ae96b242ff965c5840085e74b18a096906b487de413ad71c5b9628825c17360c5b0bcd8296c117608fb0bed82b1c3fb239f11f908795412ca09852ac85cb1610267c093304822ec157639f10bcd8296c16f608c7057d8fc84f5224108ac62c30042f3a1f9d186b823741b7a17bd0fde98214c30a59453f2285da4184e0be70f1b836dc15ae3d0b055b88544180a0dcd045d82aec2f360a5b06ed8236c73e21f311df88375ab28b081304c98364c5b3e0b8304c18b41c1a9d7e45860083224a70a424506d885ec43fce0c571ec682c5c14da1663045a8e6fc479609aca122d81142eee17f7047b827dc12ee0d770b7b829b42cc6258f1cdf8a67c2ff6204d385858116180a16e12f7491e14175e162f0b378a6fc14da39bea3c2dae14183e5b858536880fad70b44e9232c945441b9d538586008322412820811060887d24119216e70b138799c114e0c050b708373414da20f305985461614e23b86b0c2c5bbc3d3e0a9f0b9b87ebc172e0c9f04338ca5c3d9e0d2f0f8f830142cc61f9d2c428825c17360c5b04ad85e6c14b60d5b04a382b1c2f0e3f2118fd56216df227c090b8f9602415a6298cb042c2224de0a161d2f82d5b4414916f0586c68b31c5a7a0df4ab82dc524ac524ea93f2c94c1415de0b373a5494da2a60b5e050b34878dc1a6e0db70bdb829dcfb526a59056b8f42cec721e6b059987dcc2e1261390536834941a06219eaf02ddfe42efa0cc30ba1827e42ff2161535028340cd2b16a05a90287e3cec726a58a902c29ac3cd61633059985ecc16560aab05b58266c3ee61709381c87e3c10026a593c1c837d42f1a1f8d0f90858749ed16ff985358843c4a5577f9840085e7413a257b92ebc825541aaa0b550baa87d74174e1e9706d787fbc143e091f05808320481f21f770b7096be474ea0a6b0f35858cc166617b3055587dcc1b1a178d0b8485874cd92333f04fc92762b5f30def2bbc92be614d6166b0f35858cc12660b3306d9832ac3ee6) (ReplayFast.packedGroup 6 0x169505ca821548f597bed84129cfb2b7db09cd16885afb6e6da68cca5f6d4b34112973ed8fd492354949a1f4d0466833342e6e0ab7045b917b4100a70eca2f6d55b43f5a66cd347687e44e1da081333e6975b416ca0aa10f4a859e413b217bb0fdd821ec18f60dd706cc85e6c10b60a5b0f2d820dc118e0d470b6d858ec849a17e30bc987fb42e4608f106145a3b6e1da08512fb65c3b63dae0dd73076c7eb4fb1266cd2be657db6e6da16790bca85d943cca4b6d0bcd8591c128e0ca30bf152db6dc5a0c88b9b6c32242f767db121b6c5e6c3da23dcaaeb6c2d94d0e217bb134d87eeaaadb09950492858942fae083735a687b5c10a216790fdd8216c3eb60dd71e8883664154209d90fd699b328cdb4fad04e287e5410aa09950492858942fae08370fd492354949a1fad066685cdccd9a08b735a687b5c10a216790fdd8216c3eb60dd71e8897eb61b320aa104ec53eb6a35a0da90b4a82e548f5b0c5504128e7c414d20ddb05ed923542f36085b066682b6c2f761e7b0bbd822dc3ee2678d06c2820dc1bae17d72aa696332a35b0c89041287ea491aa4a4d0fd69f6243e9a08cd066685cdc156e08b733669b4b43eca0c95054a9e2b4ef9a1ed70428859e42f767db10bcd85aa47b9578ad8b6487e44e8920895205687b5ce39a0dd6a056c204ccf9a6871055087dd42f760a7b04ec85e6c1ab60dd704638241c1b3208370bf285e4c3fda0c430f465b4b6df9a0aa104ec910b41bae43cd06cc87b5c106e08050428904b416ca48cca096c32248c5a179b3716c376c16f608c7056487b448199462d86448204c2eb617bb0b238251c2e6216790f6885e542eca1e6505648328c10765d4d04f1510b61b4a0dd738e6836643dae0837040282144e19a16791c46833eadf9b67cd0f6b9df361bae57cdb8e690f32cf9b08050428822c42eb633210bcd87b4416f608c7206650f36100255cd1e4a8c62c13b21ee91b75557363fc60a330699858cc16661ecb044d8a322e39b179d296685b64631617990f99822cc11d608dd0f419e622cd9b0d0b0f85858cc2e660a330579823cc8b1152cd8b5c87d0ac59b09d93eea85de2f99b1f8b0f259f522d99b0c8904098376c118e25bb056451336159a2d7521a4563363dae68cd8428859e2919b3da333c65c3363caa3da3047183312819b08133ed88375c2cf20da5064a85d94b89a1793041b8218c19896b4d85d2971341bad734d8b7482e941bb20d0b146882c2aba9b086306ad85b1c2f25754d8f688e0eaaa9b08e506cc8a7428a9b375104129f6a411d6494d9ec88f252e29b0b15041287ddc16ee0bf70f7b833dc159a48d52b26c2b3417fa0b7705fb8335c3dee7c88a526c2b3412c273c8a926c5a7c159a7b30a126c20cc10c60be2ae26c366411ca3510a626c3224130e0d8705c397754eac2179b042d8296c2da20c5504fd82c1c2fb60d31067a87e443e1a6b81056459e362cc60cc4a3c6c7e7410260ddd05ee82c0c2e061f03044185d9c3ece0d5705db835bc19ba1edd16dc98e528b1b1fe306e5879ac112a1e530f4e5c6363f520a6d378698fd411121fe335fa9d7d4a6a273f506ce8e6544b962905060e9e1541bde1eef0524822d43d9a1ef3190d87bd4ab2a0b333d4485b4c3da609fb05788212c174a179b0502897341a8a16630f175bc3611120a29054498fd47ef6323535fa9cfd4f7ea47f52706890d4173a0d9d1d3a8972c2c660aed0b94824a41bde1eef05b987b2c112a0b091cdf91b041b4a1fb106fd829a43f222e46a706c29ac2cd61e6b06b5858cc12660b33045987e2c1b660a4b065587dcc2f965f790f7782f34fce26a5504879a034159e092530065a03612e20ba533ea88c141611600d86449bec4742e0ac91cf885e6c93aa0947052a8d39a8feb16612c485efd63eee69f50bfe5afd615d633070b755cfd6104a0c250bfe58fd617f217f92ff283584196633070b595d7d614d6166b0b19824cc68020bab216c5a7d611121fe305449abd4173a0a6b0b35858cc1266171b04cd82eac2c5a162304b18cc545cc56af58ff185bb43dda5d7533ba829ac2cd61e6b06b5858cc12660b33045985c6c1b661f4b0fb985f2c2e2609e5044a9ddd4111259550b32858a4f69177758fc7879449b2967758444890d41b3a1633059485ca413661ecb06e896554eb2a0894aebad95d4486a1633065983584fba165758535879ac2c660b33055585c6c2d667c3506b092be41bdd7e758fda82ff413fa1f77069287ea42f5a53b535da9eed4121e1ff91c7188b8c13a2511525da829ac2cd61633049982aac2e360db3065582eacc0ea16ed2fbc829c45b5560758f7789d0c46c67c35062887bb4171a1e2d0b0e829c468017bb5b31a9d6d41bdd6bb584fc87e3a976b25cb1cca89d0aa76b0aa12d64858ac2c660af3371a82c54e19175b5b71a906d4699a17ad2e5a890d42c661ecb0602897fc7bce62b4a0dac2eb4b96a2121121a87bbc2c661ecb06029cea48722624910a8828e45fbe4b51315ac7e3c3c5e53d50567572d614d6166b0f35835ac2c6609330599822cc12e6171b06558286c2d361f730be583014ce6a75610f7782e0c2dda090cb39ad74d41b060c650f768992c12a61eef049190e44c49269350567574d63fc61713249a82b3c1a462aeb0f7790e44c4926935a82488542926b0ba50fe2825c4112a0b0905728279417e16e35855096954175a38d72d64598d63f52086d362a8e65414d61633055585c6cf86a0d8304615f0d63fc61713050e83632986b0ae50b895d0d63fc65fd52c1a836746e2a7fd4ac1ac7f8c14d634790b1985c6c133673c10b895ff569faa0888afeac360c3dda314aa7eac2e741b3a09ed1c6859f562dd21704a3eac2e741b3a1eed1d655af56e4c20c00a5eac360c18ca1fb8a9eac2394699563d586e690f565d024358beead0e5410015dd586008261c2f0e179b06ad827ec12b63571067a5675610ca3904b4eac201481a949d58fc888b0ae3ab179b0f7d54756130e179b05038211ce8a95ed58bcd8796c173609870bfd919c2cdab))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac90bcd8216c3cb60b6504dd8231c3f765a22ac91de9c4a9ba170b062882ccc70767db106e585d6c19b608950bcd8796c1b4a09bb04639688e2df63f2136115288e3fc616e92aa68d32c12720ae5208a85c4ad8471fe3040987954643a1f65057482ce4189e097906cc8310c2db23ed10bc98342c112a0ad30b1987e94468557c38fca82654124a16252ee156f0e3e821690b5e1c30043f3a09790b3c8210cf63943c3869d85eecba915dc3a46a929343e9a08cd066691e34dc06474305f78267c12be0dcf0b9787c7ca1fa6f433961834e413760dbb0bcd8296c14da09fb062d82e1c45564670b961c22242e7208511e8899e0c2e620aa1115582a2419ca0c5105cd8316c12b654dd0bcd8296c1ab60dd90bdd82b1c2f0e7882b7a1c5d6c2f360b9b115599d0e14da7e70a3a1d5a0c9686092f27c182cba968755430b6793e0c139d634384dd836ec2f360a5b0bad8316c45563480aaa1d43f4dc860d3904dd836ec2f360a5b0bad8316cbeba22ab1a409790ec4ba170eb721c22242e726783051482a24f88609ef04289ec0c2e6208b1062882a848906084ebe21d3e0c10be6c43ac219810c2eb6179b05cd8261c455663d4ac21c5e4453860d9135b89410e2ec24f70b021c5cc411620c5105509120c149d4f83bd818d204c81222aab3c1c222414920c710bd29660cb6060de905f48be4413b23511068582c2c15ca16330499893d41b6617f332d85660e3fc63c950430828cc1a6616330599826cc17e61ecb044d85a44c50556838b8f87b3c1a5e16ef228182144b9060aa13d818d202c5071fc9044a85fb498695c83a38185b24f606173106288313c890754dd208e5e20e3f3a08130574837a417d20d7917c88210c188635110bee85e4c3f4a0dbd056988e6a8e0775033d81cfb3c2eb55b0386ec82c2c2e161f0b049982ccc2e660a4b06e5823cc78be1704ba81c32242e621ed11da05140e1a720b0f04dd85ba4aa9a643d0bcd831c42eb64a0305508d202dc07593d3bfe85c7c3e3e1ecf069785bbcf8066a03ae8e82c3a9407080106ec9cd341a16787d0f855f00e18021f9d0b9c82144d7da736d04bc82af480061fc122d885a642da20b3b3c788e0ea80070c892bb882b241452577d06275dff6f4fa173926fe82fbc133e095f06e785cbcc7fa0a6d32b858ff62ec20ce127b8828a4aefa164ea6fede7f48dfa0c2f0b67927f4139d79fd849785abc165e49fd84289afb4e6da0979064195bf42ec20ce1394e9d5349ee156fdb2b882eb4f31146fd860087e74dafa6da13e7e8235419aa0cf50b7182bd2f9fb0c892bb882b2414521ed12bbe87cc42eb6179b05cd8261c14da6d3cb87ec7c2c1bb150fd857987bcc2c660b330685834cc63163c952d3855df611120d992e2685e943f4a0a49168387bcc2c660b330685834cc792a09d8b6bec3004154217610670905f49ee20b410f6882e6c2f36175b1c1d92af4149d417d864487e7415ba09ef35f685a64e53a0d3b21b68e0eaf4fb0801215e82a842ec20ce1203e8343c2d9e092f368e95534c87a0d0b0f859cd3418e2787d8b1985ccc11220a33047985e0413e20908a03ec300411124f7105a0828a41736179b0bad9eaf4da3a0d0b058585c2c3e161633049982ccc2e660af30bf98292c1b9608f305248fc3c10ca08952f5e8373c2e5e16e9063885c14188a0908af5ec7b442e621e110fe4831c43e9e5c4d04c75eaf6181e080f0ffb92af61b325c4d04ec87e94a8e142bd860087e748a7a78bd046a8335417de6da10536833d2f17b40bd05369d4f4c87a170f0f47998f43e1d40bda39e85c3c3d1e1f0f36d09d584c4920a6d233851cf610ca5c4d05368593cdb427d3d0bcd85d6c69020a4ebe9ec2e6c130e6d3d8ba7919c4149d753d86178273ccc7a0dcea29ec303cc1da0d8eac9ec32242c9216c93c4e9d974f2ba775d26ee918f4125e16af0b9782cbccc7b7e711a40518f6bbba08b10bad8236c2f360a5b05cd8261c17f6543d321e8343c2e1e1e8f2338550f62d9e43dcb21ec2004174a16e92aa695f74da3a734d068582c2ca9ba1633049985ecc1b663421046855f76792a08610519834cc2c660b3304d985a2c19160a9117a850f76185e467104e7577763f22525d0b8753776154249dd0f0887e442e1e0b2f04e795534e69949dd84449ab743e9e0c0f05d29b4741a16170b0b1982ccc15e60dcb0524822542dca0d8eb56ed0b742eb6179b05cd97d74455542dd8b9883144a9ba6d1d04ec836643fed54dd84448342c3e1616330b9982bcc101608f305249aa743de20c9d0b8457d761a1e16cf2aa68213aeebb0c010fce9a1c4963a17bb0fdd85d842f36085b05cd87b6c190e0dfb11558302411aa0cd50b6a823d419c609acbcaec7b3c1a5e0c4f06cc97134aa9a1fa505878b41c963a163305508c0eaecbb0ae931ce9e974863a0b0ebd2ed617484ba49d50b8782cbca4bb09cf312ed5534149d425d8fce87d6c11b6085b052d82cec17f60c990501826f413e9585d86008222415421fc106ec822641a16170b069d858cc1666179b05798372c17360a4911558343c2d9e092f29cec33946995639d8bc8952743f5a759d055099b341bb1759d860087e741162175b0fad8236c2f36085b052d8261c16761fbb05fd8c544157a169906208208413ea2e810617982742d5d6a9d867287bc43e51729d8fce85d6c3eb6179b042d82e6c167622ab056e85a62a93b1ecf0697912763f5a609cbc4ec2eb4a63a0ae9053687b3c1a5e609d844499b3412e2318b3024828cc149216330f7888af28e3b21bd05195ec762d3217dd041095e22963b17911990822c2a63b551d053690c763d9e0d2f2e8ed5534189d6d1d84ec837642dd24470aa8ed147414da171ea28ec7e44cd9a0a6d0587834bc664208b12fd68313a823b0d9904ec5f87618021f9d0bb487da411d20ce904f3858dc1a6e09b70bdb831dc14ee08410b6e9bfb43f524a4d053685cda983b08010ff1827641bb2170905b9858cc1466080b0b8d85c4c13ca08950f948f32c4dd56feda3369efb41b52) (ReplayFast.packedGroup 6 0x17d511885722e100208890bce87f8c2f024f0b0b899e654b44a0a4904f285bc4cfe61f29046e83544107a0a3d368953c2e130608c2bb85c200411120ab10b5887ac412021f01053685e742dda25cb1ad5859ac3cd6091505e287f1412660b33068b8785c1c161e8b05d585acc3ee641f10496834243ff20c3d06b08205c18320b830f88821e2f417580b0bcb9302c94170a6d29055c82e184a79e2a905cd334f7e5620b8ff1829ac80161633050e88d0a98170a6d1c275d02e184a0c6d0f849e78c6c960b72ac05dc7cc91a9680b95b68f884106a16391ca5827d28017179d05358852c2c66083d0595837d4791967f384f28b31a8fe71eed2df95efcefbe66bf2adf9c248cf8a96bf3860282f34fce23281154590fce73e26bd4bef9c7e74102609fb0bfd9c5cc2f361e5b052a8261c118e17471bb385f8ae3e737870fd688b54cae67af32b7957bce3fc60a6520898937ca30956f3ad12829b46bfe4af2bd79c9d343dda3d55342a52bce180a5cf32979c300486aa0bcd1a669c352b9e7088906449ef8c732a0a6b0b35858cc12660af3044587e2c16560aab05b58266c2fe61e8b0525829241bea0a290b0e8f19c12727d7323f18e7c415920a4f05e69f9c493a97d7399e38869abae71ecb0be5858cc11660d6b121a595ce53ca5fe4a2b9c27ec3ff6179b06ad82e6cdea971738fce827ec2ff61ffb0bcd8796c1ab61edb0f838321c130e08c70ba387aec105a3f210bf1858e41472201719735f1ce11121fe3059285c943e4a08a5065285a9c2e2e0c370b1b87abc1ade176f0fb7906cc1a4a67b30bbe8340c2f5e17ad341959ece9b6617af0bd69a0cc11fa23ab05b585dac2c6609330f658242c171676b2a6d9c7ed4180a0a6d1a668a72ca2a26ee30467828bc178a1fa9298482252836708cd05669122414de46590bd75dace3f52089505e28a384171d7ab38fd49aacab56778b304445aace11121fe305ce8367413da16ed0f768fe1c47361ed3050e87874c66668b33c59c369c2d2e0a48b459c22249e660a4904f08371c3f8e0aa706b39fa24ba654f3384008222419620ab10b5882f1c13ce1f170b2b974cc3cc20d08b199c2224144e17e70524574ce100208892b199e4cc17c217e1067c8349af26708010444829243e021797042b87d441a4a0c0521c88285c14720999057c558ce1002088905509c8cc14920ab10b5883422e4670801044482a041bc217e1070085c04926a1f35060c859d41b720c2d048a87c22d067080104449ea4c138a0b150b8a82854122a63d305f085f843fc208490624836245aa20b9d06ce87bb498267212b1e9c2004111274d3065882ac42d6217890fc482f1c13ce1f170b4b8595c12ae1757041282f143f8a17e7068b8785cebc617970661837ac2fd61feb0b1982ccc2e66171b0fb9825ac1a120aa106029d04c8faa0856ba69d854ced6208890ff19ad4c154248d50592832942d4e08970b1b826bc3cde0d6f0fb782094178a714d051783014e1126ee2b5a9d79541112179d0ff182e2412260cc306f585fac3fd61633059985ccc3f560b6b0495825ac11ba1e752ff183672c2a708890bce87f8ccd265f3135788b104173a0d9d3c2987a0cd1260ac30652837ac17d617eb1abd858cc12660b332ef2836cc3d16092b3749825d2f0a708890bce87f8cbcaa0ca50b1b826bc1ade1f6f05c48584c12260a0f05bb87fe4ab260ac316a18320c127a086f04ba858ac3c561633049987a2c13d670093df85564e10020deb0bf5858cc16660a330fd5824ac3cea0975048e834d417aa1780b749c5cf417aa087905e482a42cd270cc320aa837aaf52708890ff19324c3cda096d0b4e825ac2e661feb0661827e43c9d4c93844487f8cc62617250f928329c2e2e5f12b449c5e743d060ac31fa085fac2e7a0b33114f57c4e62821fa9044a87b2c1b9616330599828cc3ee6092b257087c24dfc61708b189dc44c13f20df90f8a9344ada270bf504865344e1a4e0a172ff29f85495c145138b19829ac74e9591386f68260c639a0b9cb889d204cfc25511386f59104c7ef541138f768c7d2fc277813040082224c8260be10bf087f841b124c1316a887ea41b3a721386938330c1bd6163306c587eac6786091ca609ce90461557413bab08c32cdf21641392e89604a88272bab1ee85e04e3dda6812ac09cf74491a968138fd49855290270cc30bf582ccc3ee61fa927f15ff8e6716092aaff1c24d412396fe3bc14820029fc70801044482ac42d620b08a3f1d6d243fed7be38b8d8326c2c6608b30535837ccffa963e38b0e87ca287c70a190f328c872bbc7179336f1c34743f460aacbaf1c5eb4a2a955e3855085b84489e17e6bcf1cb544173a0d9d191d8e9043fc6171b0b898314c45a20cc2b771c22243fc608a5065285c5cbe120b76bd71c37e417f21676b571c7bb413da171304f282922c5c7175b0f3d8a57c4c815ce3860083224c2c23e4104cf8261c170e17870bcd8296c1ab6175b0bed8256c3e6208b10b6887b4467c14f6386008ec843f395763846e87a0c3e854763868587b2c1bd64bed0b6c52d8e19061f42b9b1db334188637aab1b1c204c16ca1e550bf282ce42f260c4318a85558e899a6263353185ce4f4c648d50fa682334133e095f0536955c4455663fd05cd943f416ca179b0bad9cb0af4c71f1f046692352d4c748d5046687c3caa9a164eb131da18c10be171f06e69790c11121739246a943f4cf060a2905449b10ad0c709cd26d187a7cbb461739044492354a1fa6783051482a24e9460c89132095dc43eb60ac9042d82d943f767c43343882ba489395da38f47955342e9d4da3a46a943f495466a032cd199d0c4c8159a385509e9c41a160b0b0b8587c2c2c660933059985ccc1466088b0b8d87a2c1b9608f3251188a94cf054aa3844485ce410a26783051482a2419ca5b2338519d28e154222ab3d389537417360c510bcd85d6c707570a386449d5844c826ad52bb88ba043eb60ac9042d82d9416761fbb3e219af0ab6470c892c9182a844c8257710bad87d6c19b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9f0fd4995442ffa47090b75566ee13f20df90bfc87c542c2a0b1506e682d3c3c9e0b8f06938593c13ae0a4f053687e3c9576081725ad52aee931245731a6690e2c2dea16b50f5a8ae0c7c42390b0b1c822b43e5a0cad045d85e6c7c9948bbb05d8329c6282721ab05dd8f6c98761fa9231d958ec13a20a6d359d87cdca2726d3b3e1d9376ad6770a6d269d9f0ec9bb66d3b0f778319c2f2e580ab69dc2e0c77554d3b84fc837e42c2a0b15052787eb44b961e6b1a669c5cc166609f50fb990e2c9fc6090f0f1392d6c3e1d563b846683334133d463b8f2f87e7c119a723b0536948eae47709f905a7548ee77560b830b479f0eeb69249891a669976a987708890ff1879b412da0b6d062f8367c119a0a6d0fd48267414d6096b0b1985ccc15561feb2ded8223c8ae61ef50f1a83632b7b70df936745af6e178a1fc50f97907c4179d63db85369776a87b71f410bea83432bbb708b538b987bd29bb7090f0f1385b5cd79565db9cf89a7528bb7166d06b38595c3d6e1e6f0ff78237cbdb561db8fce8350ca3aa17dcaf6dc7ea4edb608cd25ca5db6e972a6b5b266d9b36c95b61615058a92d6a95b728ab1d3a8260c2d060a6b1045858ccdc356cdb8bfc98d6a99b7535b04448e9d43f5a37870535859acc4161633049987bb415e60b2b055582dac2fe61fcb05d585a6c1bea5ef305248f19c129d6b5ba9ad9235296b73a750fd691e6aa6b709f904a758d6e68163a74a1adc2b947a757d5b8fd49316c52a21e9ca6adcd50c1001755b84449ab8c3fc5655b840985d6c3eb6179b042d8231c147617930ff68d54282b74b81046e5f96e10021fc92de187c229cb71ef519409c32aacb7454d2aaa5996e172a39f115a0859e2b4b73481162385a54c7620bdaa92dc5e6411f1625b84f487a0c2f717c5b8fd482c22b8b7088905448e93a98b70d333a445d16e2f323e5123b15916e3f3a08c50562825f416b1685b840296fb290b70a190f32836145f161638a02dc200411120b090460831c42f020a49051098f8a8f370a6b0b35879ac2c660933059982bcc101609ab05d585acc3ee608890b769d2a43f9a7ac1052485874c236619b0f1685f54de95619b8400822242c420a21058487ca465f5769b85798792c6955669b8fd4831b4184a720b3a8d9886c3efa0afd19209fa243ed60d61059983014e816089b23ea825c47d7a1667357485c9a91370a6b0b35879ac2c660933059982bcc1b161e4b059582aac2e3633150f458292c2d664294a58dc5df4e319731b86c585c6cf229631b86258292c2c6609330b35890d29a370c052e655d46e14d61e6b04b5858cc1666173305b585c6c12361feb26e55846e10021e710504993541ac16e1b84449289411121fe3057985c6c13363315052499fcc2e25721b84d79f1caa43762a914555886e196616b30f59858cc1666173305b585c6c2fd60d1b26e55e06ebcd60aa13e158322410260d970fd4905ac119a0ccd0f8f85c7c180a7bcb05b082384412e73a939a582e6c3f360c5b0b2d85e6c10b60a5b0f2d85d6c1a7608bb0bdd823ec128e09db0f9d87dec150e1f8704e385f6c1b760ac704438e7c47e4235ff0416993ac10a2383b059c87b4415920b653438879547f760bd91f1085f4c3f460db505be593ae161e0c4f31b587b3cfed61ee306318598c9ec617590fec5fdae19121f9d0fb187c8caad617dd226a834743c860b7d06d687f4c12b20ca9060458dae3f8a0ba504b887c24a6960d830f769512aaad70c89040985e4c16461f530b919552c89aa1e5514de8205282d748d50bbe93e52bcd77a6b043485b34b8560d970fd68fb94cae57a6b8fd49f2ac175a73ab2e158365c180a48d50bbe921ac161e498931b09462c2e3e3cc32eaa88dcc18a236a2a435d75cca316171f37d587c7cff5739952fea9882adf57624921c89d584189e2fdf3924834bc609e1ecf04728932ae75708cd066682b343e3e171f06cb83014c49243913ab097554f7960c4f051c8bf7ce4920b0f04cc834bc609e1ecf04728d32c3d960dcb2b55c58cc16660a330bd982bcc1b161f730400825c475f6552b05845f2ae1002792b046683334159a1f1f0b8f83014c49243913ab097554f7960c4f051c858e45fbe7249058787eb413320ae906978c13c3d9e08e504b882e946996578b0f6594d2c2c661f09058485ecc1b16552b8b1087bc43ea2230abc95d70ac1b2e0c05246a85df43f5a5d7328c585c7ce4565d812d128d3347bce1ecf29ce8d32ce86a2f8105728c86ae4570b0f24c498d84b9525d54be15c2b34b85717ad3615da0cc2efa08fd0b7e88eac16d6176b0fb5858cc12660b3305b98282c2d161ecb0b15829ac3f660d7305c5830ac3de67ab2bde5c5c7cf72a1f1eb5e5c7ed497161f4d046683334839543cb84008cf0ce22a0d210fa85372e2f3a1fe320548c9042ec651cb0b8985a8c11ba1e3d0fa15472e3fc608530fa15072e8d963e412a4482e1c14b617db06028e7c4b9c546cb860285b8414da52f2b565c22ec1576179b052d82e6c1bb608db21f95732e1802794b0fce5332e1002171b044d88d7c2c660b330ff482dcc1a66221cb865c7e74196a0ab50bee9ed2c6ca20986b7a5c20042f020a330b19832cc16e629aabda5c30043f3a0c35041a8e882e6970bad176654d2e3fc60b730fb9858cc1666171b06e598d642e25554b8fce85f743d322ab6bca5dcea4c492439120a5828e4186a08351c085052e18021f9d39d498924872216392d2582bd4196a0ab51dc65692e17f66da1052d829a411b649d4b125c27ec3ff6179b06ad82e6c130e1ebb39245512e3f4a09710fe28248c3e126b8b04a95212e7f221ee2b825d9824f81239f1045d82aec2f360a5b05cd9de2e11b66bd4abc5c25c4124647f3054290e243d356b8b97d585a6a97170d030fd49e82c3f5a498aa1c5d962c2c7277550b0c87864130e71d50b1a5962e3f3a08bb0b5d8862c2d7a4a54a4c5d4554ee16518b9fbd85bb44b9622d50535859ac2c66093305798202c165609ab05b585c6c13360cab05d59722c3ce2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cb06e58226c970e080f226bc29b499ca39beac6bc2014d1af756121ea5235edd2e1fa904128285c13ae0a4f04449955c1bde1fad33c49f124b5ce3751262d82ccc3de60c8b0b658372c1136428706e79f65c112a0865211382922caaf1f8f222b9295c6ea24157044a8372c16661fad262d5055e11120ba5043287eb498b60b330f79829241452098f05369265cc0194a57844482dac3ed608eb0b1982ccc11660b730f6587bcc3e6642e7044a5115e11120c153ecb82d0c6ea20b6b0fb5823ac2c660b330459826cc16e6168b064587ccc12723c9505dc87ee43dd20a910b6487b2493ce1f08becbc7eb4f8924c5b059987bcc2d960c6b044d9d56ce90e435b3ead5265e11b658f1052d832d4156a0bfb3da5827d2dd2f73c738f395a5aed2f0825307655a5e1002179d0ff187ea4104a6de706aa87d54152e0b010640825743dde0def0fd69d85c3eca08e50b7287b943c5e75f5388b85c4c3f260d830f7687a74183a67170579858cc1bd61f42b38bc222419120a490b64829c485b20bab0bd5824cc166617730ff987a6cf8b67c5505788288c83ce39f12d3382b24dfa2175ab88bc22242e360c9b0b19822cc1b560df3216c82922ec2f08890ff19405c112a1ecb04e599a9c2c66093306c18586c2e36099b05d585c4c85b27a891a008274cd84e0da30b148366487f616e93e665405e11121fe305d28319410ca0acf211382924680216f306f9858cc126608b306f587ecc17160c9b0b8990f2c15721f42b6f3c2224c1da0989040082224c1da0ab10b5887c04b48d49e785d691b02e3cf0b43067e87bf4adcd41e784098376c1076179b06ad8251c8ccd56e78fd482094f9ce4ae6bd73c7eb4b5cf08eb24a68b4da95cf08890bce87bbc2f2e7826a173cf254af8d7ce7840085e743fc608133de39909c1aaa1f550580832041bde1fad325399a9c112a1f65047285b943dca1e2f3afa9499c2d9209ed053890b643d3a0dab05d585eac183a1633049982ccc15e60d8b0b8d85dcc3fe61e9b0b8987c24f8b67c550fc98236415e20a23353385e6c2eb609472d33820ec1ab646678b638fc8490955a679cf89641ad4cf0ddb1cf88efc4793d5267844487f8c102634010524858cc3de60df304d982dcc2d160c4b054d82ccc11660a9104258326c10f2680d0b8982ba419b20acf0fc987bb412a61f09051187ec4cb4e179b06ed8231cf34e3f210bc98236c10c60a5b05a387b8acb4f1e7b1b0f98b8af34f08131cf88b11cc5c60a5506ca85e6c3f0a08c704bd85e4c10b6086306a387b8acd4f1ecb04e5858cc12660db30f4582eac85b234010548828a410f20a6d0b749f9c4c01a0aceb253c22243fc60813060a82e9418ca086505679089c149234010b79837cc2c660933045982dcc1b560c1b0fd982e2c1b360c9b069187d442e26162d069682be415a6089d0fd88266411b20d9904e985c243c5e0aa305789689cb4b60a55054a87b1416f6177b0bcd8216c128e0cc735d45689e2eb6179b06ed8e27c73e21f9132ad5089e14526743053698032d84f080b0b0d8266cd53a3b8ab213c22242f3a7827846e82dac3ed608eb0b1982ccc11660b730f6587bcc3e663c9533e395f1e10ca2ed4b3e3c22542dca5bc6bde3c7eb4468d5bc784448f254611e0a48b9e3c20042f3a1e6904b4835a4110268c7041294584d2b20b4330e3858cc2f660d8b0fbc823e42dca1f50b0e3c26cc2d160bb9043299922dd8f08010bce85df45d02098705c385e1c2f360a5b06ad85d6c187617db05638256cee8e1e6904b4835a4186e65db0b6b8275ca2c268c78ff18342c1616163304998362c2e361e8b19239c4542e257747844487f8cd7f651470b9287c94194a17170b449976c3f52082505078892c6a220b8f0f658372c2f32163305998aa841466170b0f748c62aa28f080104449e11c156216b10f8082624cbb61fa904128205c142e5a478fd69f16c16e61f730b1982ccc2f660b6b0bf587d44c88e0c151fa494d2ac88f179d3a2d95d8af08f1fa904129bc1c3f5a4c5b059982ecc3de61ff306458262c2f1608cb0b658372c3cd6089b3943983b4970f0801044487f8c3c726187044a85b943dca0a490b89831c42fda7e5b0fe4823cc2d221733043087b04e1f96187844487f8c3f4a17a50b898292467861e1d0b1499b3412e24c1d3e2d91c7479297287a1439976c3fed6287867299e0a850f0ba525119d21c11296c87adfd87ca2990f1ec10b485d21e11121fe33aad87a743da6172906f25a21e11125c4d0472836648c0e458d0bbc82ca4c5996f079cf89976c3f5a4c5b0599821cc3de61ff3064585e2c11960dcb0f3585fac113675070407983b4131d7507b90387c3c3c721ff727039641e11120c89060a9d56c2dca0a490b64829c4159263fb0fe45381e3fc6089523038594c3e854607844487f8c2e261665054490f2ae40f0c010444832243fc6081330768293cd7aa0d950b2795fec112a0c65043285c4c14920ad3051485e4c15921f910ff6834c4185216d1257855fee3fc6755b0f4e87b4c41915bfbb2aa93072d7f71eef06f7829b4a7f708b5262658fee3da25a48a1fdc23941b32089528b0937ee73a20dcabafdc22243fc61e6d04b68259c14ae16b70bf785d7c3dee0bf9041287ea4bdf71fad377ddf56c3d3a23511ba855bee3eb20d2506819176c941662fab57dccf0c97aa1712b97dc27e41bf21ff6b17dc301411121fe3245d87d34b3760a6d3bdd87ea4caf61e6d06b68259c14ae16b70bf79af6c58820a6b0b35879ac2c6609330599828cc175616b30fb987eb4100234cd1ef382f3c12e27c5b0f1687c242c420ac114f283582caf708010444959ec1bc20be10ff08212418ce1fad2c898972c14d616331855837342ccd567bbe3987eb41002179d1a668f79cb0f64b8b0f3482da43dce1f3705eb8de1cc6365a2512e5825c43f8a284b244d561ee1002179d06aa87d543dde0acf0b768972c12e2166b15e5878b2ef77179d0ff182d742eba1ec304e18370c17860d1305898239c16ae0c5d0f2e8284c3c26) (ReplayFast.packedGroup 6 0x16330499826ac1b6617f30f4582eac3f9a1fc919238f6ac2d21421f9fbd98c6ce6de0a6b0b35879ac2c660933059982bcc1b161e4b059582aac2e361e8b0b59933bc85295fefa88a8e7c42dae0ddb0bed85e6c14b608bb062d82e1c6196724917ef8275c17ae1fd70472975cc69954defb18d8ec1caaaa177d2c77829ac2cd61e6b0b19824cc16660af306c582cac155609ab0b8d836cc2fe61e8b05d585acc3f9a57152277933bcba020a7104f682994822a3dab3f2d533be11120a490b9482ca490dd44ef84b88912ce63558ef921a8e9d4520a25cb0b19832dc3e6e09b30b4589904139a6acb31249d584931272490b6b82f5c174a30c6b9b7ce9d44b960cb73a0987cdafadf56fb059b575be3e9a08cd066682b34196e1f37059b9e5be2dc2716106929346a92df08890fac82fe480de1f4d046683334159a0cb70f9b82cdce0de0aa104129a5641a16170b0f85858cc1666173305798362c3f560dcb0f35823cc2e125c5b0524878a42c52486f8bbc8275ae0df1e633b4787e54d1ad406fa52682094166e7c770bbe837f4f75e0aa13f2c9a562f75f768f0fca858943fae5a253d9c9da6c8a260cb6bed7c22243fc671af2757879b412da0967052b85fbc2ebe1ef705fc9bbeae35f0ca70b8b87abc2ede0b7705fc99f5c44954eaf844485e743fc6452f05ae8270c178608e705ab82fdc155e082f05fc829b4da5e7b310bbe96894ce5e0a490f788339473961e4b04a58352cf6721633049982ccc3cbe0b733ee8878cc1816405ab397c20042de61ef33024824cc1666167104a5834cc6795432f84b89f124c0927fd4b697c7d34119a0ccd0f2f9063c3f3d452f840082224c45e1e8106f085f84144e172705fc829b48c5e1f4d0466833342cce418f0633518be945e1e273caa9283c18cd4a2f85d285ba4816e0db8b117d70bc13f20bf90f3b570be1002179d23e785b34ef9e0d5505aa85d543eaa0a9705808320414ba095d0fbb92c6c8fea166137fc88beaef9f69950bf399f3e9d6e4fe2a3e7c2004fd9e0d810bf38785c9fc60d17053682dcc2ee61f730b19824cc1666088b05b585c6c3d160dcb25118dd44102e79550bcb83334d8217ecfbe6787ddc1aee0a6d256795554cb1e177d0b3b9ece4e86a16f6a567c7d34119a0ccd0b7b9063c15ed7ccfa66796b9c6ea25dc2a667c20042f3a0d550faa82c0419020acf0f17829b4ae9e09711d83961ecf8b60bcd3f3887bc4ebea4bb4aba7c7d34119a0ccd06f79063c3ddd6b4fbafd9da3c3eee0cd7051385f9c16ee0bf7053687ea4ea9f698f3bc79913c1bf217f90b0a9eb8cf2aa0af7040087eb4760e3ee50b768972c96b675110535859ac2c66093305798202c16560db3065582fd4a89e178130cd9eb04662a4d5b2c895513e87b60800b227dfe3c101a48d50fd682f34fce279550b3b9523cff5616f6bfc7c2bdc91aa177d0fd69462aef1f0b1516ef82f1491aa56b137d8835dc2efa16630fd69563c179a7e711cf89af54dd1e0a5505f15563ea3160af6b2c7d55542efa518b3caa82bdad31f1f4d0466833342dee748f057b5063eb49662493ab0919c2dd1f09472f6a85d1aed1f179d0ff182fe4c21e0b5d0bae82c4c11ce0b57224787d34119a0ccd0f2f87e7c14da748fbf389523e9bee53fb17405123e14da790f0fcf87ea4f662177d0412820049bee1e5f0fd69f1241b3a7fd50b0e82bcc2de609f330249cb442c6609330b99879c4792a0b730b5587cac2f02170906fa87c841242178cbc87c7ea4104a710eb487c2674181a36ceb887c7eb4f89225cab087d5cdca6ee56f70fd482004104a59b7390783604102e0a6d25079e5542f2d4a0f9a3c8972ae41f080104449a03c3d020de10ff08789c14da7955063385bb44b962d51067e894b2d01f08010bce972dc1aaa17550faa82c041902090f053699fdcf2aa1eeeb3fbdafdc4b961fad23fa9d7d2d7ef08890fd68972c2cd675f5049982a241b660cab2fbc537de3f3a08130f66822d4c7ae09fb0bfd85e6c3cb61f0706438261c118e174704168fc84b1626de33a3855bde1002179d05c0879a412d20b690be387b9c186e088106ae85b5c3f5208253e3b85df4100a1fad05369ece4aae20cb70f9b8e654a4360a6b0b198287415e61e4b041582aac2c36099b0444968942e6a0a49343c8279471955377840085e74cb6e0b810f34825a41ad20b690be387b9c186e0d010b2e83574ecee17a90434834547ba20af30b19826cc2d1630c6bb3bc20943f5a631b28899f1dc2efa09d1367487cdcd0ee0bcd0b19971daf8ef2b8b0b6c571de1366168b05358a41474ea30c7065b82e9489ae0bd6b43bc7f8c15e609ab0b0d85c6c133624350b35824cc1b661e8b0fe582eac143641150fea85c4cbb6e799518639da6c1b460c1504e9576de10ca09ed05388c98ccfaa0d22b2dbc20943f5261b72cdbc329c2e2e1eaf11258d344a8a961b7840096adc1b024eb70fd693f8a9d6f0b730fb9858cc16660b6b0bf58fee2b56f080104449f2dc3d020de105f085f84f26d7cb7a65b972de91aa6cb78fd691532996f08010bce8355416aa17550faa82c0419020a5d04ae87eb496362086a05bc5a2c3d161633049982dac17d63fb8ab9bc200411121f4d0466833342d9a58370b4087a041bc20be10bf08212418ce16672c6b8789c3f5208253c9bc349c3fc6763705b585dac3ed61633049982ccc2d160b8b044d9abeaec6f1fe31ba89b0dc182a1ee53e1b8360c3d06171311cd87c6c5822525abe1bc7ee46e821f42b61bc5e74e8b608dd312d87a2c12660beb3223560de11121fe337639cf5c2e4a1f250b8b830dc3d5e1fa9041287eb4112a67d78f658372c2c660b3305b58dd4498b573d7a46b9675cbbad63d784fa87bd4106a70caaeebd375c10ae45d6a6ebd575c2f2e45d6aaebd635c102e45d78fd482094e3ad59d78f9b832dcb1ae16d6b8ebdfb5cbdae76d72c6b87fdafdaf4ed72f6bd58ecfaaa1f0ea76bd9b5cedaf170f04029ece2cdaf58d7048787eb4b5ce3751262d82ccc17661ef30ff98322c2f16)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bb0bed836ec2f0e39f11740aa9043f2a09250b93928bc3c4e63ff2fef87bb418ce315f2ea4828742ccdaa41b1ff9067b9483dc4105fc9e1fdc482565b041299f3bc48363ff05d382a5c3d2e1fef048f9497bb88363ff4a2082554174e0a970f4b87fbc123e659f0fbb65106c7fec8412eaf832c4178e16970bab85f9c1b2ee8418b708798cc93dc841bc3fb1a0540820bc70b13834942dc2793ed020d8ffd4d02ef8106588595c2eae0d2525c57be06aaaa1e6306928340cd4be0c01064498ffc2dc20c0523df836c4176208d755c082f143f8a4124d5c0f9604a3165d730fcb82f34b44ac381048ba76042c2dc381b1ff9789489ae0b173a1a8315b3b031fe305d2825c4bb2a089506c1823943dca4ccb0b8979606182ec1814b408595414da518b0fcb82144179a0b310628a860418ae63ff1cdf827ec78425b7ed0c0cac3474e9c1818fce98ffc2eb608db16b185e6c14b608c7055d82d1c7e420a3904be888432d033d1128c587e5b4d0317e72b2f71a0610ce0d9738af7ea063f6aba81eb8085eb5050292815b8087ddc19ae17e7051382ddca0bd92818b3487f1c2c6e0d37618060a0617f2cc810b3487f1c13ce1637069b9596b990308010bce98ffda102095506aa82d542eaa1f550fae8269c174e0a970f4b87abc3fde091f05808320414ba4a9ee840c20042f3a63ff252f879a412d20d6905b485f1c104e1ee706f3830dc126ef7018f5b91c7b6e031f59538075c062d6e17ef10ab91dfb4e0317ad75808329c112e09af0f378c504f8e5eb018400b4c042d021e813ccf827e41a4dd301b1ff9e27d86020955768070c06ecbe799f047e85bf4162a23472eaf7b406174e0a970f4b87fbc123e6a7eda80d4ffc3f6a0acd5480b84042cd21fc704f3858dc1a6e09b7063ba280352030b25055387c5c146e0daf04b7823bd1401e101c00082d8411c2fa014f008347c11bef200cf00e580412aa0da70b4b824dc135e081f04369f97b2c03f2010b368359c2cae1e6f58007e80613c20bc7041385a9c174e0b670573a280610da5d5ef900fa00504020cb106e38225c3cae1f5758006080618020b4105cd8256c2f360d5b04a385e1da0020bad480082d3c171e0d27040098ffcf13e659f06c093f8c621e765ef400c5b0c19ce17570fb787d7d6003086d2ff274006c7fe7154c800c5adc2fde175f10ab9d97b000363ff047b87ddc19ae17f70bf38289c3dee162705fb87f9c13ee0b770bd69c17aa7ff449f0f3b58ffe3f3a081306ee82f74160617030f818220c13260d930bb387d9c12ae0d5705db835bc143e0d5f056f833743dba7cff0fa682334199a0acd16dc8597c2f3e0a9f0f7c82fe453e216e106fb5f3fe59a21fa93a7f993fa99ff4a4d2e155d3fe8efe0bfd223f593fe153e1e63246a85df48f1a60ff0b709b2dc1bed60ffbfbf83494befd7f7f8fd69b0fabeff1f59245f8301495b60bad219f8597a8eff086d3b2f5edfe16666254adbfc7e742ff61ffb0f2d8356c2e8e1ebb05f1970fc68e56d7f8409822d45c2e1ecd04fd837ec2ff6179b042d8796c3e0e0c8704638381c2e8e082d36f185e4cb1620b530ba985a328cff6bcb3d3fc33dc1a4a547eb53fc7eb4a4fe1fa9292f549fe3e9a08cd066682b341bde1eef3cb782bbae8ff17ad252f551fe153e781b067b511fe2f5a799ebc3fc25542f4e169704cb82ebc3f52607f8fd68798cdf7e565b3f2f5befed87e1f5906929e67c91aa47bf860087e742efa48bf046a83354183e161f058f831042c820add04ee85bbc180a0a6d064485bd413f60dfb05fd85fec3ff6179b042d8296c3cb60d5b06ed85cec118e0b3b046d85d1c3d7639f11f9088544147217e328c58b19c13de0bcd223087cc43d3208a90b5487a142e4621870bac522fee2be1f9d04099462ccf2a56fb0be187f0c3d26085f1c2183014179a4d252d9fc251c168e179b052d82e6c1bb6778aa19fc3734737e09fb05fd9b6842f360a5b053495354cda9793f86008322412820811060887d9c2dce08673daa92354180a518b053382f341662175b046d85e6c14b60987055d82fec14720a6d1d3387e72b87f1ff915d15b0feacb6799f0b1385fdc11ee0df70ff3827dcaf3d683f8f538325c175e0b6f067793f7cacb61776afefc5bb468f20b9ca7efc7d641a4a799f0fd78340c2dc248d505369462c18de5d73060282f34d3be5edf0f7a859bc732a620b2e2a8383c3d6a16b534055a77e537e4573312585e3c2c5e0e0f29ea8333abdbf1ecd31eb5bb7e172e16ef372f5db7e18021f9d0bb487da4184e0be70f1b836dc2f6e0a7729af98d7c3eb2799f0b9b8301491aa177d041c822ec1576179b052d8376c11b639f10f318349414da0c8928c5822dc179a3d1124ea87cc43dae0ac90f689ae54e86a0ab6a9afd0d7cc6bf565b056b50d7e3eb2799f1e855757e13f20bf906eb98c7c109e0b270bc78798cacbe505f28af9c57e172e6e5ea8afc5d3c2c2e0d4f2b7d5f97e11ee505f1f665b97e153e1e9f2d2f5d97e3f6a6832ab2fc5fdc1bee1fe704fb9c17ab4bf0c9f292f5a97e40be45daa52fc7ed417fa6832a92fc20042f3a659f382f8355416aa17550faa82c0419020a5d0fbb82fe4953e6f9f05775c17e80be505f8fda9f224d065405fbbcf82fe419ee6f9f8f3198c7cf73d779f8f3195e7e873e7b9f2b2d833daf73f6b4f04e287e5410aa0995049285894fb5d439f85509596c19ee48d50bbe9e894138a6818b2cfc7d64c53e599ebccfc7ed4d855599f8f3183494fd3e0d03324f8a72c833f0a6d1a665fa7e1002179d3c0d8355416aa17550faa82c0419020a5d057792a7ea53e7fe3280a54a7e2efa7e74b14fc27e4162a1e63318f9927c3f1e0c4f3e449ea4ac93f1fb52b7d5127e2dc20c4ebc4fc20042f3a0b810b34879a412d20d6905b48209c3dce0de7051b824dc3d6e0bb7238fc21dc1a0208810fd6925bc19ae7d1f318fc2a84bfc9431f98258c042fa3f1e6306929f5bca27209d1060297fbc9bde09150fe282f1417ae1fd739b79087c14d6166b2e80829c413da) (ReplayFast.packedGroup 6 0xdfb053d8baec109e0aa16d90837641a1e0ae9040282d946439af11844487f8c15da1e9d060ea6c442d920a490f0e85ca42e260895063287e9572219b1186448204c3e3a0ac90f68879341a0e179b04fd8281c2d0e2ebb040e82a8411a60dd90546b244410a20d0ee688c79343fa24b6305466d446af8623ccea88c2c743da21ff13f58694461002179d05cc85e6482b5b9118ff1859942ca67988f488c2dcc12521708e488dda5cfb2e4becf888d321c1001b1118400943f4f4e20d0b058585c2c3e161633049982ccc2e660a3304458792c2e361e8b06e5823cc94466783314387bc4112a09090b38834142f021f990f226a846c7fef1e0e508c30043f3a16690bb487da43f8e0c2704f382f9c2c6e0d3706dbab04415aeb4e13f0e6b0463eb2a0110fda8349419123d0b060285f6411760abb0bcd8296c1bb608db1cf8a83043e9a08cd066687cc4156e08b70f68927541591a0118b9b82b3488fd801184fc82fe4162a0dd70600832250fc20d4106a48235c3fcec7e10b70b9f861a4aa7e18536b28838fc3cbe105cb61f8717c216a704d787dbc16eed5e10bd7b2f86159aba80c5f0d8ffd07c20827049b87adc10ee0cd72eb7a2d0307c363ff7af082554134e0ba70ff78247c3eee527f43a07d786164e0d274af075786c7fee840caf0e97841542b500d2f0d8ffc3cc6b1e1069298c842fce17f7047bb3d04159a0cf778f0c7eb4f73db1e18ba78213cc7feeee10b2b827dddd82649f426082eb4159a5d5ef770f3b84142eb6e0e770d8ffc3f6a649f35a76db878dc20cf70566b1304175a88c0e370fbb04189e0bad0566b1303b5c31faf0566933fbd5c30bf94cb082eb5a5c21faf05669297ba5c385610fa682334199a0acd0b6687c7c2e3e08670f4f8327c3f4e0d970b77a538569c3375104129eb9b29c3a0e10be299e24f8924c5b04b882cccc0920bb30ff98322c2f1608cb0b658372c1136f7a17070dda5c850da0e1b1ff87b3dbac2fd610b9c8201410a2685b0f329d5842eb61f5b066d82094fb127ae7262d85e6c10b61e5b0599826ec118e1fbb0b7d8232c1b963f210f2a87d94e6c608950b6485994b9e21f42feb0c2c3db6420c4eeeb0c315473e2624906ed820942f36175b0bddb9585af420b0ef2b0c3004c7fe0851563061587990208670fd38365cddbd9961d4b0a5e843f4da961f8b0b45852f420d96f8b0c5bbc159a787ee8b0c3004c7fe4a4d04128219c3d3e0c9f0fd7a830413a21f4d0466833343e3e171f5bd082c3c10a2080531249d585d6421fad262d82ccc17661ef30ff98322c2f1608cb06e58226def421ecf0f32bd18414d239f139b68376c2f36175b5630c2cc42da243b1332d7d18618021f9d040998ffc4c82175b0fad8336c2f36085b0f2d826ec3e0e0c87046387eec2df6082d1f9087954643a1f6539b187c642e3208950b6485f74168216650bda87e4cbbc5f7a1a5c38313b6f43eb216bd0d83b4189d97a185669d1fbcf430c01064498ffc3f6ace213afdab8843e9a08cd066685b3541420cb104d8836c41762174906e38379c112e1f81052087f9c18ae1f9705fcb4285cd4291a10fd68305c790e5ae71ba89316c16660bb30f7987fcc1916178b04658372c1136161725c3a5a83a34308b52c7864687b64263ff041287eb4cf127c492d738dd4498b60b330f798322c2d960dcb044d90a1d2d4344d7048b79a86c7fe177d17408261c1b0e179b042d85d6c1a761e7b0f9d85dec104a1fad336699e24f8924c5b059982ecc10e61ef30ff98322c2f1608cb0b658372c1136d8a10b9c9da5cfb2e3b81044a90a1c1b4a0d85048b762863c720c17342d85a54c8b61617058bac286970e6886e850c2014182edb210b0b682861912081331ff9ad3c2eda1f6d06768359c2cae1eb70f378324c13ee0a5f05cf82fe4fce2cb2104028323c129edb2184129da5dd6431fad2d738dd4396430c0131ffa14843ffa0a0317408261c1b0e17870bcd8216c1ab60a0705838256d2a42085105c89876c16820d752d6a65486c7fe0b31064685b44f6958521860098ffcbdbe09fb06fd85e6c10b60b9b070387eb4104a5ae71ba8b7884191e08510598832342da23570ef10d83b4129d9e2186008e9ec9f41ae21db10a58839c4363ff0f4b87fbcd69db6218be3830dcf13d9621c310832c41b8e0897506061886c7fe6b4f06b38595c3cdea0c0f510c225c3caea0c0e510c300419121f597760832c413620bb105a485d241b8e0de7044b8795c3f020a41506087e74c7fe1f4d046683334159a0c570fcb82e5c84c20c0569e0a008413f617fb0ffd85e6c3cb60d5b04c38231c2e8e1ebb1f9093344b16180218fce8204cc7fe1ef51940832d42fba098706c382e1c2f36085b052d834ec117609470f9d82b1c147216391f9087a642fc60be30b9185e4c10c61758e9e0c7e74102663ff04289216dd3821ef51940832d45ac617dd342d8261c170e165505ca85e6c14b617bb0b238251c1b7617e3059c8328c16a60978f4e0c7e74c7fe09fb0bfd87fec2f361e5b06ad8261c118e17470f5d8fc8414725c3f1d4582f8bdd83b4c1059282a9c3e2e0a3706d7825bd418263ff0fa682334199a0acd0b66859bc18de1faf0681830149cb61ffb14df915ccc4961fad06ad8c13c2c5e72fb0bc78333c3d7669df051c87b2c1b9609992b556d306c7fe1e63324fa130549830acd7d4071306babe6c2ac260d8ffc193e7d6f0fd38227c2f5e0aef19d19e06b1183162704fb85eb4c7fe754f067b7830613f2178ed060f3d0417f29f410f1b836bc3f5a683ecfa0d72dc12aa0d376da073d072e8287414da0878dc3f5acb40cba0fea0410da928106d7b2d030e830955069b836bdb6831fad712066d063f5af3412eaf9db7b96835d5f341f62d062f8e789ef9a0c2004111263ff652087a0413c20de10bf08371c1b4e0d670673838042e021fa76aa082fe5d0820a26eaa0d8ffd0a820a270b7099a6cc93d85418fac98ffc3cc67b9f1a3c83674173a63ff0bb08338445560b9b062d8256c2f360a5b06ad85d6c1a76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6b3dbf87bdbf7e308894df8821257be19bf1c2f8a2fc4152e1eaf506062fc77be217170fb785ebdabc20b772a2a820942c661ecb11256f7c63f5af340eef8c20042f3a63ff05c0879a412d20d6905b485f1c3dce0de7061b85addee0185f186588371dd441b9f18466833342d9a0cb744f887cdb93e31f154008627c6131a09cd58f8c2035dae209c50b8abbbc42ebe1f5f52608227c104a9ef1eaf087bdbdde396f10bb787dbd498217af0412b578416ed96f18bce98ffd55e21f5d04d382a5c3c3e091f353f820943eedaaf1f1788239c19cea4c10fd382095abc20a26f178d8ffd39e2b371043bad884bade0825066b673c62d8663ff041282f143f8a0bf70557820bc180ad5e139d48c32cdf22524d05508825c16c208e12d2a82e6c3f360c5b0b2d85e6c10b60a5b0f2d82b6c1a7608bb0bdd879ec11f6168704a387b1c13b6093b0fbd82a1c3f0e09c70bed836ec158e08871cf88fc84c7fe082d56d8b5444fed63c5121f16cdc63cc608255260a8e44c7fee7b16770919fc45562ddf053695ac3dae31fa90f31a17443f6ac0316cb88595410aa39f16ae88376c2f3609470536a8ac3b2e3179d0ff198ffd8ce2175d0b6187b0c1786d5e105fbaf7443f2a09250b1298d0d2762c3b1041782abc1542168f0b748f46c14960933058582b641b320b4ee338c5e74c7fef0710fae82a5c3d5e17ef048f9a9fc3eee9271677087e5527619271b1ff82a8445560b9b062d8256c2f360a5b06ad8251c1b7617871740a51c414da63ff11e6651c63f2a09250b12b0ec4159e1e2f048785ba43f1e08e506cc8d32c9bf60ad8f838c20042f3a63ff47d8879a412d20d690f73830dc2d6e08775b10975bc19ae1fad24b763ec7b362e7b16af082ddc3dee87b0f3d8c5fdc1a0616e12f7461ec7abc2fdd10fca82494c686097749d882a85876216770fd698dac3ced93b1b1ff9063c175a7b9ee1d8d8ffc19c222ab0bb082e6c2f36175b21e16b6c63f3a081331ff87b8c10c60a630bc985f741aca1f830f2a8334c51226eb0ecd8c7d65d9620a550fca820156c62dcb10400822256d620ab10b5885d5c3e020989040b8285d9dc255e305b9858cc16d637512d236dac614dac6b1677087a3db642174ee358d8ffc154222ab05cd8256c2f360d5b04a385e1c3f5a82b1515895ac45d02431f6f1868ac63f3a5f71040960ac6c7fe177d33c08963bb96308897a5887f8bd96308890ff198d0d2962f4b18f36825b414ae5efaca58c7e741026c6315b18bf7442f861fc304118308c2eaea0c10536a42c42efa3f172d9f8378b21630c010444832243f5a66cd3e249316c16660bb3043987bcc3fe60c0b064585e2c11960dcb044da04c43d1e1e39045aa34c4c49240612bb897355d2620b410bcd85abc190e09ad055682bc42fe20c1d056487a742d921eed3aad8292561426c86c698d8ffc15420ce1115585d841736179b0bad834ec2f761e7b2ea4879946e2de931860098924b67e40612e6a8278c2f360b410f4a82dec10120ac4c098d83b42e9dfe31b366b24441bb1de31a62d82ccc3de68e3133669b4731c630c0f2cd18203b6c6363ff0fb79c6bd9dc20bad29a4718c6124a16255e1885c5c3ede224b05178233ce35e1ecb06e582eb42c660b3361c882dac2e160aa11ba89e9c378639c310babafd433863bf5131ff8345c3c2e0a6d61c883384455617612af182e6c16e617730fb985e6c2c660933059985d6c1a7617bb044585c6c3d160dcb2ea49288c102dc031840082224c7fe16810f408378417c217e104248312411ce0ce76af08289daba2f5d131a1bf744132a09250b12b2f44fb5e0bad61c872f46c7fe0ce1115585d841736179b0bad834ec2f765d495ae87f746c7febdd1e77088aac12b60d5b0bc38ba04c7fe7a24fae8c20156ba379370f137574610aa0a690634b3b8419c25042c2e8e634410aa0c551cf88376c2fb6179b052d822ec2f760c5b05c3b074411cea4c10fd3707462f3a1fe331ffacb44159aa4c13d9882d742d8609c305e182d5c2efa564d104b99824c6c27249051c82abc2d1e082f05a78266411ca09451e088d32b65a3089f0b4f85ebc166e0d97057787a7cf4feeae10550828c5f1a263ff0fd699b34fb124c5b06ec82ccc15d20dcb64889996c161df8d18bbe8e63c175aa650cc68f19454982089f0fd385ebc166e0d97506082b3415de1e9f3d3f87d65bea2bf51f59095f0bbea3eae10550bad44b4aa1fad262d82ccc17661ef30ff98322c2f160dcb0635879ac2fd6089b4ea882223d6a3088905d6a994498b60b3305d987bcc3fe60c8b0bc58372c18d61e6b0bf58226d3aa37ae733668376413b20ae9648882c3c3c72f1110402821453ca20a2958a88313c7076a5110628828cc4786163374889bbeb62a363ff0bad87d6ce4e233210bcd8216c18f209bb0fdd8c8733ca3088905248d8dc2d9209ed39b687f241b4a1f430641835e34ca32d371ba8719461112179d0ff198ffc16ba175d0b6187b0c13860dc305e18344c162608e705ab879743c26169f292682b3410da564d0bbe83494180a73a9326882a84412e0b61047082e6c3f360c5b0b2d85e6c10b60a5b0f2d85d6c1a7608bb0bdd823ec3df60a0704a387dec150e09c706dd82b1c110e3f21135b9d444105a0d9d05ce8307415dae391051485ca4fba24f711e28858cc2e624e55140d82934155e63630b3187b8caad617e50fe978e4661f60888d1c8c7a7ca8fdc391b1ff9843c3f2a418edec8c30043f3a0955046a8335415aa0da70b4b824dc135e081f068f87ea50022607f78b087d34119a0ccd05f7827bd6322082568c8823db6323a19168c8c5b841a060c052daa6864611eeeb21053687eb4cd9a7d893e249316c16661ef30ff98232c1b96089b51488376c17b6179b042d827ec140e0b07175db344415420c1d06ec87a7592220aed0687821441919a2918644abc45f1220ac9051487b44b56609ed053887a74183a1e4d068385e6c140e0c8d0f0882144b3aa0d0efc48d8ffc3f220c8d05038381c120e179b042d8356c1376) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd329059282a9c3e2e0a3706d7825bc11dedae165b4834942eedcb69e99482494a4420ccf473487d34119a0ccd0b66859bc18de1fad053698ffda6521ea7064b828dc3c6e0daf05d7823bc19ded9693f389a16c1c1e554d0bc7765a7a6520b25055387c5c146e0daf04b7823bc1542a6515888785a7a6520b25055387c5c146e0daf04b7823bc3f52dae16334a39a7a6520b25055387c5c146e096f0477a83038cd3d3290f538325c3c6e0baf0fa682334199a166f0637a6ca42eee8fa9055088aac173608250bcd85eec3f5ad329059282a9c3e2e0a3706d7825bc11deeb21699482a9c3e2e0a3706d79316c16660dcb0bf5832241026d329059282a94134a0aa70f8b828dc1b5e096f0477bf8c4cd9a0e0f06ec8201410a20ae90b3c63ea75d52177d053698ffda6521ea7064b878dc175e0cef174087ff4fce2098705c385e6c14b60a070b4385f6c191208130f8eb4ca419921ea7064b878dc175e0cef0f2482a4c103ad1a9062aae6a41c1e08511081a54842da20c4d2eea6e6a7a6520b25055387c5c146e0daf04b7823bced2e178ee8d4f4ca4164a0aa70f8b828dc1b5e096f04779a16c2f1edb2107076baa7a652daa904028383c2f1ed329059282a9c3e2e0a3706d7825bc11dedb20ed54c20943f5a63ff699482c94154e1ea70f8b8325c146e1e3706d782ebc12de08ef06779eb9cf89267891ba89316c16661ef3064585b2c1b96089b05369ba3cfce263d704fd837ec2f36085b05cd8376c130e1fbb0f23a78842caa17e35f948383dc1c238e706676fca618020c890fce8204da6520cc904d287a9c192e1e3705d7833bc152657a1108187af42da243b1065166ca7a6521ea70f1b82ebc11de0cef0b70a9f83a653832904db831dd93e21fa9650860ca618020c896d6487904128209e104088304414221611046482f1c104e16a705d382d9c15ce16e764f88204cc7fe09d14be482a85ef9216e10b1387ea4104aa0c10fa682334199a1e670533aa8a42eea1f7517408261c1b0e0b870bcd8216c14b60a07058382b1c191a0a8d0f268253411a60bd30bc96a8a63f5a0a6d040082224107ea651061f9316c17fe0b3304ff82ecc10e60c8b04658372c2e5617eb0b7f837d419fe1fdf0fbf85dfc16fe0d7f04bf879fdfc6266cd0f1c827641bb217df7888829fc3dbe1fbf049f836fc3d7e0abf0f9f8277c1a421f510544858a416520d2922c693073ef930867056687ea5750197c9d3e487ea54181a7c9b1ff87d34119a0ccd05668799c14ce08670fd4a8f245d0209870bcd85d6c1a620c55059868f27fb9216270412bc723fb931f9d31ff830141a4a0b310bad87d6c11b633010bcd8216c14b60d0704c38381c15760a3954e485f74196a1e7d04a66a7263f3a0835055e82a33e39363ff0b13beb243f2a085504ca824942c4a17310f938229c2eb61f5b046d85e6c10b60a5b04c382cec3f760bfb35e182c9caa9a0926fd64d8ffc14da6d7eed64eab24132e0c1f5ec86ab262f3a1fe36ac482d742eba16c30f618270c1b860bc3068982c4c11ce0b570fab8237c3cba723b04e887ea509921e5f44f887e7c199ac8c94da461326119a7b310bbebcd247756db497864b2327abc22c2b0b4f7c326c7fe0bf72b26820942d3e448f049285894c442082f0557aed245082161d0f788986c3c960d4b05a5858cc16661733053587aac1456690edda4ce4ac1001db49d5a4a6d2617ee082545a46ad263eb22c2b314462d26e21e0bf6f9a4d8ffc3f3ecd490b4fb578417ee0dfd550888aac104a419f0492820bc3f5a432ee6a4c2ff417ee0d250602821b5e892e64974a4ace2495c20a333968858cc2c3a367af4a4c7e74c7fe0bc50fe291294155e082f0b3199824f81239f1045d82aec5e3e179b052d82b8c3e460b7b04c38231c15f617dd04ac90423cc931f9d040998ffc154220970470878c417360c5b04ad85e6c14b60d5b056d879ec11f6168704a387b1c2fb60ac70bc3ace247e420bc50fe282abddf12082efa24c7e74102663ff4bc482f143f8a0aaf04179c12c412e08e105cd8316c12b6179b052d8356c15b61e7b047d85a1c128e1ec70bed82b1c2f0e39f11f90bbe275b621f230b9185f742f2609590bf29c7132f13086d63c482a856711c789b565828e4169e099959c492b843c6672d1049985b9416a27d94d9c4c2004ea220b9d06ce9ff542c3a0af33968858cc16e6162b0f8485c243ce20c2d0bc087c842ce9d589ecc482fe43e2ac9f152608795c3ebe9ef1044f76627bfe21f4d046683334159a16cd5f44b862580121fa97f44786261b8e0d670b33ac7c418cdfe898f31a7a237d130de70f5bae7c33d130c010644acc2419620db10bd885d24112e1e97046b82e5c3f2e0c576d448f635cfc1da898ff38209529120aa11e4a828cc1a661633059985a2c3d960c8b044d829b4c7fee7a10fca82154124a1625048b82c5c94460c1768d08f44329130a6d0fd698ffccd9a7ae73ec48dd4498b60dd9059987bcc11960dcb044db2444116aab094b848321c150e179b042d8251c1b0e0cc725d88ba047e42091705f1ac4442cc60b16cb84c26b42d5a1663060e82c5cddf67a7104f687bb4eab628cad584c24942c4a0917588882c5b6613d4095684b7425fa12b1f10ff78337dda11fd0984af837bdda11dd09842f87bbdda13d5e17a846b4263cde0a6f58f8821bbea1363ff520488aac2ec20b9b0fcd8316c12b6179b042d8296c1ab60a0704a382a1c158e17871740ba825aba23f217f0485e5d13e20856ff04e382415ee0825053698ffcf5ce37515a886382713e216f70412829b5d64263ff2be1b1ac456ce431f04028373caac6172ef504c32241026176d0fb6823b419da165704fb8297c173e0825053698ffcf5ce37516f108323c10a208b5064682ab418c67b4aea04c327c2e3eb1f10f8f69027abc2aa1104fb8297c173e0825053698ffdcf427e71042a82494e442685b0be78253caa9a0c8ee004c59b43cae0c5f58f88367bbfe31fa95260b77c5f7e20967052b8795c2fde1f5f044f8b105abc2) (ReplayFast.packedGroup 0 0x34ca5c182e16904e2821543f52))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe3601d6876b066b609ac1aad0156c1958115a00ac0b2d80cb024b4345b830b010b410581f9b0de60d66803360b4c034d0ea6835301534329bc12983c9a0e4c064d869303134071b0cc604c6806307a360e8c028d0646e0f0c1b0d0e860686c12181c1a1c0d8303000340fea0df405f50cfaf87ff03ff40ff837fb05fe01fe877f60dfc05fd0cfe04fec03f83dfa0efdc0df835fa0afc02fd873f03bd415eb0fba05ba835d432e812ea0e75e1c7400750fda05dac19f809fa0db5816d00ad41968016b079a039a824d7009a071a868d070d60c3408fd007ec10680faa1bd505ea01ea87757e0dd405d50cea04eac1da80daa0cd5813507df411a801ab0faa03aa86d5705aa01aa875503556195409550f2ac1ca80caa0b5d0d2a052a8095783150115437283b2b06ca0f4a83a561a940a95014a0e4ac1928092a0895c3e280e2a1b140d158145004541c2b030a0d0a808541828082a0815f0ff207f281f906f960be403e50ef2c1bc80bca19e40f7d80d70757413cb87b903b940dc835cb05720172873961f640f6502ae81d906d9416cbc06c83aca096401658799039940ccb03be0d328299436f804ca1c65c18c808ca0864006587e903e94374b05d201d2876941b4816fa05a5fc334806fa095c09a58069075f43d4b075200ae81a906a9602a40ca50252e08a400a506be0f92c1e480e4a1b2582c9074941a4a0924012502bef07120312828900896197c1c250612c1048004a0fc407c586f102f14078b8371017143388038b0f6204be86b1602c41cc50662819701314118be00c4034500be0ea2c1a88128a1e458391069141488388b02220f3e801170fc207c281e106e160b8403850ec2c1b080b0a19850742052e81a1786a102a1405083e0b03820d8282c16030405050482804102014000b87fe06fe417f03bf306fc02fc867e609f801f90f7c83be039f41ef3f033e0d3e829f01de61b7803790ebcc1af00af2027c1979825e039e40cf3869e029e438f804f30e3c0fdc81ee61bb80bb901dc876e016e43373c13701f3a079c1b9d82e7006e41d73035c0d5c82ae00ae604b808b9005ce1f380f39039c069cc327012720139878e038e40c721a380a39011cf810e020e400703fb307ec03ec86f660bd803d90eec06ecc33b013b201d9c3db01db206d81ad980b60736409b3063e023e80e7410f83b3a00d9e1f580f5906ce02cec33380eb21b5982d6075641ab2007c01590f2ce1fbc06590d2c052cc38b018b204598216001640f321d980d990cccff04cc0f4c83a606a6602981c99064cc0930113200980f1983ef02c643a33834601464123002330f0c070c8186607bc0a19010c8706030640833c103000321fe81de9837a017a413d30dde037486ba00ba61ce80ce90274e0f6807690db401b4c1778077a1dbd865a025a43cd20e6806690d34f829a009a438d018d30234003483ea607a81ba9074e034ec35383b520a9dc1b500b5219a80dbd826a016f403530f54035486aa40550195204a9e029c08a900540cdec1e50137a01bd81ca06ca4165203281d290694e0528092900940f14c1c5038520c2987af020a4093a0ebc1fc905e4fc07903b920dc805c9867202724013b035e076481b206af60ac802c90e64e0cc80abd02640464c01903e9202bd83d201d24369203481d4902a4f04a400a48392019261a480a490124c189008920f881b8982e200e243b1383620662413103d1307440e448322604880889004483c206c241613e1d08050904840084c3c101c120609868200824181008130404000487fc703f80df880fc072f60cbc09f1025ec11783de20ef10378005e87dc786dc02dc436383e7b058e0738869c60a700f3d039e86cf011c40a3b821c001c43f600f630dd805d8804761e1c0e1d030e816c066c41363f806c07ac416780d6305580158872c60cb004b10458019ec08380e620b31c06603a620d300931868c028c404630e180618874f41a780a7a0831e00300fd103e80de8c17a0327a093d804f000741ba00ba30ce804e8807470f68076886b4078f604d008d10068c3ea01ea2075105a802a886547c12a002a21e500e5181940294404a30e2802288214001460f90079101c8e1d900d9102c800c8c0d2035220a9180a407244112200900f110388f0d88058883440144609101fed0d08c1820082200110ff007f082f870ef006f08278007861ee008e10070c3ec01ec20e3d06b00cb080587e063c1a3d07f603f6c38c03f4207a186e802e8407403b4302d00cd083a8703500d5080a8072860ca004a10f90c3bd8147a0f210390059087487834801484124002430f1007108188602201c210610011ec084000421fc1c1f800f821bc00bc180f0037040b830ce004e0807043d8035820ac1f01600e6083300130608c01c3d061ec0878368205ec083d8350067b4007b8050079043fb81fbb07200320869060a4002410e208110021040083c3f001f021d800d81816006604130300c00f4083a040d0035020a81c050039021f0007dd80c002404020303000d0087004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4b055e835f41e9a0b7d0706811b237ab176505c98114c16a6165508ca82f742dab0a8b06be83af41d5a042d07bd813ec1df604ab075582eac1fd604a705638119c30b20a4a8b2ac13f415160a63050183e1c148e04ab06d583dec1d4e0a4b051e83df40a1a1fe488cac3a2415161e1507c38291c09560dab07bd8131c174e0ea70525828f41afa0f7d0f1c82f2433311e15827e8280c1d060a830df28505609560f7b05ee87f961afa0ead06e646f961d120a8b07f58129c14960a3d06be83af41d5a0b4906e682f241df60ecb05d58119a2ecb0e89027e82a2c238a1ed90cac82f241aa20fc9055e85a9414960f1306e982f1c1f8e04ab075583e1c1f4e0ecb05418280c17461d248b52c129c154e0ea7025583aac1b560bc706fd8291c1ba60acd09cc4749609fa0f1306e982f1c1f8e0427025583aac1b56045b05ad83e1c1f4e0ec707dc847041d960a83084282d8a238b0e89027e82a2c2e0a04ab05e38374c09060a93078984e1414960abd06be838f41e9a096d06fd82fec1d560bab020d8111c12ce0b49050181254370b0ec3051544e1609fa0aa707538269c1d560dab05d583d6c148e0e5b050183ee4210b0dc30582814fa2e0b0e89054583fac09360fbb04fd83e1c094e197906e983f1c1d560f1b027d87be414960a3d06be83df4145a0ebd05a4837943c611ef9820083a2409fa0abd05be835f41ada0e0d071e8270c1692049507548128409e91979827e82a2c09060f1305018292c13860abd06b6461e614c20e80883cc13f415160b93022982d4c14060a4b0741828f414591eb9820082a2c1cd60aeb07bd83ec409c20e210f1c835f4147a04cd0525829b4154e11398755837ea3c730e89027e82a2c1d7a0ead05a48286c0a360dab02358291c1b4e0a03052583a0c147a0dcc8f6cc3a2415161959055e83af416920feb028d812ac08d60bc706d3875661ba6155987898292a32b30d7d04e6813341ba6096d09f482f1a38b309e507bc45166092a0a2a8c2cc3a241692181906f2866641ef913998e8c813f23b330e130accc3acc1d951999827e82d4c1d96040b054182d8a253304010744828c41c621d28884cc2a2c08a60fad0525814f41af91d1987368374c1386048305014786609fa0a8b05e983f4c172604530b34460661d120a8b07f58129c35120b4889f4c12ac13f51de98874828022bd30f2b04d583eac09560dab023582f1c1d4e05470fb8463a624d20b7c8874c359c3ed30ff507c045da616920a4b028d811ac1b4d156985a484004148d116987c98294c2cd30a0307098292a24d30e89054583fac094e1dc905a447ea60802046104b083a0227530fdd0ed4c2f2c149515a987ae83df233530ad702738295a3d530a87025583e1c2b6211288e54c395c1b7114a985438361c215304ab05d583e1c094e0a270fb8474a616920d910740464a6087a0a288894c13f4130e0d8706d582eac1f360a27055c83ae41fa60bd3021182e0c14051dc984de8292a2b9309eb07d8811c4172204510f5846b26080204fd079583e1c094e1f710213836ac1f360eb9055c837a417d20e8106ac8280a2c930a8706c3812ac17560f8702538289c3f1315b10fb845e2616260ef88dc4c3a2413221bd1077c814a41dca0b488f44c3ac41bea04ec8d44c14f4149512898744826241fa209b1024283b24162a09c905a444c2613120a69073483b2232130e7507c0444260a320bb88f04c3f4c17a60b1302498702609fa0a8b07c98294c3fe30a0305258291c1b560ea68ef8c3a241f52046905a4447c61fd60a1b028d812ac1b56046b05e38291c1b4e1f71827e82a2c1fa60bd305898124c32e30a0306c98292a3ce30aa10dc0459c61eca09e904aa83cec157604ab06d583e1c1f3615b1079c44ec61afa1db1875e82d222b6304fd07d18714223630eab027d47ac616920431074046ac624220f868958c2a1c38220d868a58c3f941c5118b185d58361a21630f39051083ae22e63041505fc46cc61f0a0bb88998c361c16f91d31825582d6c0909193187c682d9c1fad1e31854e828a22c6311610920468c61fce0f770920470c61e560fab0255811ac178e0547099046f461402150104c44774609e60e4a8ae8c100409fa0959072c8280c1d0212d182a3811ac1f5514d187738143c2ac110d18200813f41d020f2b07d5812ac08d60e6b06cd8151c1ec20a0305f483ae238a30e6305014514634c20b9a8c28c12ac178d1051828e82f4416e117918b4883ce41b360f9b0255836ac1f0e0427099045a4608021b11099083e1c0a8e04ab02358366c1f5616108d88c1004178e04270255836ac1e560f9b0b08c3a040a820ab88908c12ac150d1c11825582eac1f0e0a27099047f861d560f5a8bf0c12641e3213e1858182f641f0115e1875d83f4c17560a268f70c359c15ce0b670773827dc0a1e18e18ab083c2a21c31561024547d861f0204d1076446d86144e095505d583aea2ac30e8b05958798222c31a0106bb479860a560e4a8b30c2f1c1fa51a6187558356a24c30ee706bb4718614020afd028c82c643f430f81058186e8617ce0fe707bb4768616b218a08ad0c280c334304ab07c3446861e5604ab073545a8616ce04568d50c3de41fa61ca186ad852861d560fc68c50c3e4c17a6050505e3812ac16b5132189e0813f23a430b93050145486150a0e5302824448617b20b028f10c2bf41bc60ae3058144886143a10808e10c608417a5142185e382f4a304304fd0546812341d6a0fc3050144f0617a60fd305c98144c140511c1827e8368c08c60a028d60c3a2415160add076e835f231830e89054583e2c08960b488da0c262416e20d7106e882ac41d91114186b882e341c2e0ee7021b4490615fa0ee307b182c0a30830ded054983f4a3f03051d053a83e3237030bed06b183c323b0309e3027182c0a33030afd06b382f9c16ce0fe7022b83ddc177209e30581442061402098906b882dc41d6209b10a80c3b441ba2110187c083b2415ce1a01877382a5a24030a0104c48124415220a708800c36ac1435) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x193b0d7983f3a32771e630f358280409fa0e8b07e88746c3f360981028c82ee408ae095705b38379c141e0ff70ab08122c15661d5b025582f1c1ba6048305018130c29ba1b5b87d983dcc1c951d5b874482a2c1fd6049b07dd827ec094e170505a48292c20660bc909c947e6e1d12098908cd8374c178e04ab07f58426a23370e8904c482a2c1e260a4b06d3811ac0a36109b85a4827241d920a010558867b23a370a010cb587b8417720db9028c82e841f01121b874482a4c1ba60bc7025583fac094e0b490cfa835442e0915eb8d9986bcc1ebd11eb873b85b8c16ce0b2b04fb83c2a39d70a01057e83da409d20b1f074f8267c173e09b907d2865ae08ae174304ab479ae08020e89027e82a2c2d7a0d5d0d95812ac1e560feb02538292c147a0d7d0cfa83af42e0a0b4905e4825443f260e81050182f040986143d0a6e46cae09fa04c705e38374c09060f1305018270c25a60ebd0d7983eba285709ad0b36460ae08020e89027e82a2c08a60b9305a984e2c150e0e8706c3812ac1d560bab079583fac09360f870253813ec1f4e0eeb05138280c14961079051e83e4425320a510a0183a041f620b490f1c83a5408420ea889c5c13f426160a03074182a0c2be604ab057583dec178e1423071e859341c620bb107c887ae226170f8702238291c09560eab06d582a6c08f60dfb050d83a9c2c2616c309e147fce161204e706cb836a227e70b030ab08768a2be70a8b025386f9414960a3d0b6a46bce1d1204fd054585134157a164d0c39812ac1fd6045b05ad8129c16920fb90cfa8292c1bca0b050fc98370c14051873827e82a2c1ef60bc70a118120c1e260a0305258370c154e09a7075582eac1eb60dfb072d86b4c1f7209ad058246cce1f0e04470523812ac1d560dab05e382a6c08f60dfb050d83a9c1ba610338200813f415160f13052582af43df20d7d09da8270c2fc516d3856883e0235a7166d0e4144b4e1d120a8b06be8513416fa14a307a683ca408da1b0d06fd87bf41495115389b1841423ca70a01057e87e041f1a0b8d0581839d4081a0f808fc9c13f409060a8309c9c374c1d961ec307e34664e09fa0a8b04e382f1c1ba604830af14724e17ea0b028a49c56c433c60f8705238151c09560dab023582bac14360fab0f714784e1b920f9c8b09c504c1d111a1387258558416e60f0a8a09c38c421320b488809c25b408da17e38590813d237c70a6305d18280a3bc704e7025b4578e1e960e928cf1c56c425a21fa88f71c4e8c1f6116e38745839dc1aee0b670773827dc0a1e1561072583dcc1e151363870b8568c327a0ee705ec872a23cc70afd024b82a5c32060b6707738115c1aee0bb906dc82c64224113a3894c811c23b470af307854568e15fa0417070b82d9c1dce0e77072b84e0c160514a3827e82a2c1ba6144d024183d34140613990761837ec17f60eab05d582a9c12ce145905254508e09fa1b5d06e98373417260e83050144f0e15160d7d051e8292c08a61ef88f61c3aac1f4d16c3857583dec150e0bb1052887b6417260b530f1c45d0e16ce0de7050783fdc31c1154386e48650e163a0f9c88a1c3a7414511e4382008610c09f91a4385be82af41d7a14828a21c3c7414b91843872982c141cda05230550813d227070b1905dc4760e1516097b04fd8129c149a0a4b0229825b2250704a107544720e27320bd28a41c2f1c35fa04ab0c0c47c0e16920ebd05be46c0e14a60f1507824740e0a3a0b708a81c4c242441190385008125c152e0b6707738115c15ce1c2c8a01c13f41c26129d07e947ff615160bc70d7e812ac147a04a70525467f63be20b7c88fec144c27791efd875582a9a2dfb0a4507a246bf6178e0a27025582eac1fd60d870ef883df22efb04fd07bd82a1c1efa0e550ef88286c1c360dab05d58291c16f60a0307268144c1b9a0e8307e946ef61c7a126889dec298c1fa51dbd872a877c417a611bd8c2883faa3d7b121105be45af6319a1abd85be83df41d7a164c8a5ec13f41caa1df106e982f4c1436048306d58291c1405193d85008105c1c2e0b6707738359c1cae1c2c8a1ec280415fa0e03058c8660417720f81072b8255c32ba0ad107738379c1c860e1707fb85b3229bb0afd0e3082c0c177216a1073b46d76150e0bc706be83ab41ba5195d85008115c14ae0e5705b38139c1dce0d67056b8385c1f020ad1028c85732273b04fd05458374c08a60b930525859341406129d854183b2a393b0a8b022d82d6c094e0fb905258294c0a09131d8726812ac12f5151d88e083e1c09560a870ad44587616ce1a1d84db83edc1e3a045c8a0ec284412fd181d850083b8414220be107df827fc1bfe0d4f0cf6c3e0423db0d67057382f9c16ce0ee707f3827dc0a1e0f77057e83a2c3dc21561057983dcc0916116d858183ecc1c95166d8744813f4319a19f5025382a9c1d4e09a706d3812ac1d560dab05d5811ac15d60b1b07bd82f1c09d60f5b04d58291c1cb6051b06e982d2409060a93050183ee41b861ccd093a82cc41f5d122d86f383fda385b110907c0450b616ce0ee7022b82b9c1aee0bb909e6c3e0415320b028ae6c3fe41eaa0a7088e6c2844165d1ecd873b82c0a2d9b0a7106ea8122a259b0a1107b74733608020a310aa64633615160a8706c3812ac175604a70513875622a9b0e81094c82f34168204708b26c3a2415160a3d071e85da2289b0e89027e835f41c7a0b4907f58106c143604ab0755836ac098e0bc706fd8291c1ba611c1024183d3416c609c3023646c3609fa1e0d04e18403408da1139020d4783609fa0a0305b18111c17e60eab0733828aa201b04fd04e183b0c276a0a2b05fd82eac12cd19f5874482a2c1afa0f7d055e83af4135a0a4b07898374c178e0fc7025583aac1fd604fb07d382d241b9a0de50d3ac12741d951275820083a041e620951028282f341d2a09c1051444ed61d120e3d07a682d240952046c8f5ac13f417460a63050183e1c088e0a47025583aac1b560a8705e3837ec1d4e1635022982d4c2ca9163585458374c1e26) (ReplayFast.packedGroup 6 0x1fbf02004c8462b62354107c38607c09560f3b0d9f82b3c242d3011827e8e7844dc21b3f025d83aec1d560bab027d8289c1ba61aef05c983a0c278d39e1827e827f417fa18bf05b1813ec1d560ac69370c2b3c091e1bee9570c13f415160a8707438261c1b0e0b87025583aac1b560bab023582fac1fd6049b04cd8136c17b60f27025382dac09f60fa704b583bac144e09bb0c0f862fc1ba61b3f1b108394c08a60b93073183a0c1b9a0a2d0226836b41d5a0a4b0a0183a541bca0ae504f28968408020b510c1583ec41e0204e092d0c10041d120e01028082b64169204450754825cc1f8a05089550c2e54454132a188d883f1a45430e6f06b783a2409fa0a8b1290815241e9e181f07bd813ec1df63541025583aac17560a83025383f1c08ce3d409290c2fbc6241392186e98394c167d312197e08d88435820acf0df74d88609fa0a8706c3812ac17560f8705138b90258430a8b05e383f1c09560eab025383e9c1d960a4a97e0c10041d1204fd073183a0c150632c1027882bc414920f9d07038141c160e04ab0755836ac094e0e8707e382bec2bdd32c19c608373409f60eab074386b042f4d38c185458113436ba1217025583a1c1b0e04a7075582eac1f4e0a271ea0c3b2c5a83109706e94d50609fa0f7b027d812ac1d560f8707e38b90614060b9306e94990608020e89027e82a2c1fa60bc707e38109c144e0e27025583aac1b560bab023583cac1fd6099b05ad82f6c1ff60f8707a383c9c094e0b6b06f583c6c1ab604fb028382d1c164e043b075d8361c13d61ac106be83df4157a0ebd0c0f87b7c3a7e18bf083f82654172a1bff073282594085e0a7f05c483a0414060b1d07ae82ed412e60a2d06e6826b444020f9d052182d141fe122018200813f41f060db307bc82d441f620a210fd481084144a09a48dffc13f435fe0a2d05da82a7414060a2902578630235ff04010744813f415161c7f0abf813c415e204af07ce84b5c1495157f8744813f415161f6f05a4828cc1c661e128e3fc13f4176a0bef0501441fe367e1bbe8fdfc3f041c420e6c8ddfc10041d1204fd054582fbc14961bef0501813c415e20bb5075983e72317f0401027e83f54086a0dcc8d9fc3a24347e0a8a8e9fc10041d120a8b028087f7c387e1a3f82328299412a91c3f874482d2412a20fb5051647f7e08020e8905ca839bc1692095105148270414591edf820083a2409fa0a8b06fe82ff41dfa0b930b8f838040a021f6f058e8119414ca096505c582554313e0aad04d683c14333e0b230ecf813641d4a0aa50d4f4767e080204a50b4f4667e08020ff306b985a7e164a1a9f87da82ecc145a0f4107ce4627e08020dcd0560810b22e3f0401074482a2c243e1b97053282594085e0e810ed083b7a243f0a8b05c582b3c3edd181f820083a241c220f11021646fbe3f2e1f6f07578485a2bdf0a8b06be82af414960f130d77c7f941ba512ef84db83edc1e3a0e5c8c77c3b2c093a0dcc8fb7c5bdc3b9e1d6f075785d3a3adf04010744813f41516099505ca850bc386214f7099083a941e4a0bc707e3812ac1d560f4707938129c1e3604fb07d38715c14960f13051e835f41d960ebd06b982d2424ae0e8108978356425ad112f827e83acc093a0a030ff283dd41645142f8200813f41ad20b690a6782d6c2a420a1e8ee7c3fac25ee19cf854583fac0a3604ab023582f1c1b4e18968a67c12ac178e0bd30fa7c394c143d174f820083a2409fa1c310a7b84c84178e0fc70213812ac1d560dab07f58126c13f60a67078d83a6c1f4e0f9b0bfb8280c17261e0f05a4838f41afa0abd0dcb83c4c1bca0ecb092b83a041ab20f3908a1826cc1aa20e188f07c13f41d7a0d7d051e86e5c092a145705158388c2f2117f787448144c2bee18a705a4457de1c7a0d7d055e8545c372d16f787c38465c25ef04ab07898598229ef040107448715c372e0f13051e83f4c1afa0bc707e38109c144e0ebd025583aac1b560bab053583fac0a760f8707a383c9c1e3604fb07d3825ac08760ebb05a4837941d96125707408475c33ae0b9307ba878dc1be60b2305ac83d6415291e3789eb83d6416460dc505ae8127422860dcd0528826b415c20ea089ebc35cc152a0b5905914675e25ae04fc88ebc13f412aa0a0b0e6b84b5e1d660a028e6bc2e4c1eea049d05168373414a209ad0b2b82c8c1ae609c5075082d7415c1165787ac826cc1349125784a88450a38af0abd08534515e080205310941835b23f2f0b7d055e86af2372f0a8b08cb8292c2642185102534465e15160f870523812ac1b560bc707538625e17a6109782298292a3e2f0401075c83ce414421d1785b083a022a2f0e89051e835f41d7a0b4906f285662242f0e8905458268c3d6a17a70ad883e8c1f0e0a470255836ac1ef60ba7075386ccc08a60b530d5e8292c147a0d7d0dae87f943c72042d05e4869d22acf0a8b05498374c1ca60453023c8292c147a09e506be82be41aa21e388bd3c13f42d8e045305c982d4c3e4e0a8b08e08291c1b560ea70525828f42a3918a7875e8429e17ba0d7c8f93c4f1c1d060a830a0a857ca3a4f0afd022b865ac16ce0af30f664589e15fa0497054b83a5c16ce0ee707f3827dc1aee0b0f09f944f1e09fa0a0305b183e1c095604c68f63c11f41d9116c785ee835f41efa04bd055e83af41aba121b0d99850ac1b5e0f8507d28711c239a141d092386f543039124785088127a388f1bd5082386bcc1e7d104784f78280415fa0e8b0b0383da415d2041f058f873ac17720f73022b8295c12ae0b6702738379c141e0ad707fb8392c2ac20a1502458272c1bf1160784c4813f41d16127b06b282d94149e0a2f06df8137c1f7e1e6b07e8853ec09860a03024182a0c1ba618510ead453ee1402117b05d083fd41b420db9022b82d9c136e0fb70a21445ee14021c610d9d866042da5127b850082bf42bd61f3b051a838d40a6a097f06c08140c1b1a0fd7071b82d9c1fce0f9707db8355c08ba0db9077983f623e771d3b0d798113a36770bb90cd4827e23a77))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b90767811bc13de0def17bcc262442f20ac906a782d3c5af20b67028e891e25af3041704fb8d8e413aa0dd509004c5e61dea0b8c90bcc28041ede096f0277847b40a3a247905b383f5c1f1a0b8d1a3cc39d43ed12479857e839dc141e15611d1c83fdc1bce0a3707c682e3414ea1c9299dcc280415fa0a35071a836fc12fe0f7f027f812fc4a720d8c9f5cc7b1c1c952eb984c482bf415e60bd907518376408ba095d04d482a2269730a01057e8ece46c72156105958283c2dc60b67022b8e76276730a01057e827dc7bb20ff69e9cc2d0c16052d398573853445071253987eb828dc16ce0de7050783fdc5c731561151c4d8e609163e191d1ccaf6415f92a39874583c2c09160f7302398392a68730f0b07b98e0e615e6116c941cc2bf41ace0be705b383f9c13ee0f77198c8122a57b30f0b024582bcc58e13dd985b38379c1cee09571cecc2ee42fc20db898ecc3e1c148e04ab06d582a1c143619fc9d6cc13f415861b84996cc124c1d9522d982498716279b3130908404b36609fa0a8b05a982b0c14a60a03052582a0c1fba09e5076549d661d4e34189dacc2a2c13160f130ffe83f4a7ab304fd0545891641fba043d1a2c8b86416fa12690255829ec178e0a8d024682f4c1d6a0fc305e58952268b304dd07b7491661efa1afd054383a1c130e0fd305e9812ac1d560dab07fd83e1c094e0bbb0283839ec163a0401027e82a2c30422f1905018364c14960f1305a5826741b3a09c1023a4b26609560a7b05e381234151a0bd307e183ad449d12f19827e8360c1306099c9d8cc2a341b060fd2998cc11cc14e634709e8cc129c79912d1985458129c393a0f1505254a4661516098b19e44846616063e19823985b8a5c330a8704c38361c09560dab05d583e1c1cf60a270e104d06615160f7d09d482df250330bc7051386bf409560bab07ee810f41b0e18e895f4c12641bb20b0291f4c10041d120bc70713812ac08d60f2b07f58572243d30d610c3c4fba609fa0a8b07e982f4c23fa0f1312748364c1f860a4b12f888ec249d304fd05458280c4a920f8705e587af25ed30df50758845024ed305130789865c256d30401027e82f1c084e04ab06d583cac1f0e0f9b073d88b24157225a90501835640a460e81055a86e0244d325b107404f1a667220fd29634c3f4c65420fcc9234c26c41ae13869820083a2433c632910238888c414a21eb093d4c2d2415960aa904aa4cea615160a4b07498129c095609c692d4c2f1c084e04ab06d583cac1f360e7b11144daa609fa0d9b05e382ae408460bd29154c13f415160e13026583d2c14060f8702238291c0a8e04ab0755836ac08d60b1b06cd83cec16760a1b07d583ae415721df11894cc52412a9212985458fec458520e930d9f8364c138e25f10525488a63e2e2029055c4b0a609fa0a03114483e1c1fa604ab17a4480a6080204fd050c8110c3ce20e809de4c3a1c6f620d8699e4c3a2415160f4b056583f4c144e148305d583aec1b0e3e7104aa4bb261e5a1de3050b49b26151a048d0550837041d0122c992388100279930e8905458292c24d20bcb0215810a436c20bd29fa4c490417192f4984e383a4a6e931261092049d26143a0bd104b84ad2609fa0b83070983ae4601204ab06cd4952609fa1ff105454a5261b560a4698a4c10041d120d7d055482d2460a20e810760813041451224986b882e342c6213089a24c10041d1204fd04b487aa414060d7d07c38111c148e0547071e812ac1d560dab02358366c14760f3b054d8286c1f560ab904aa82d2458620e81029083c841d5122898200813f4178e04270255836ac1f0e0f9b0501825a41d712f098744813f40a260fd305e383f1c084e0a27025583aac1b560bab04bd838ec09f60f9b075d839341d7209550221810641f9a0bc905f24b02615160abb02138255409960fd29804c13f415160f8702538292c367e2d31055d82e0c1b560f9b075c4b7c609fa15a11738497c6095604a69cf8c13f415161ea90d608edc41406051307e98b4c4178e0fc70213812ac1d560dab04bd8129c09f60f9b07268292c1d720a3d02218373276e30a8b07c38291c09560dab079d82f1c1d4e1b3f0aac83f4a62e309e907b2813127ce30aa905be4b9c61b360f3b04e382f1c1d72095507e9835e41d252c71853982c0a68e33a310581491c61cc21d169c38cdd443cc52871820082ae40a820f389fd8c12ec1d7637b1875582eac1b8e0a27074983f4a47630a7b054382c341d9a0f7c92d8c42c4080139b188de877c2536304ab07f54c6c64ea2124090d8c3a2416920feb050d8146c3b9e04ab06d5811ac178e0ba705238369c273938b18df1813f251630e79079c4c2c617c20ee107c04fcc614020fe104f083e024e630a8b04fd8129c14960453055e825b25a631b3f0ad8857824a631ea90d6086fba5263044107404c4c61402041106f083e025c630bdd13e84d8c61ee2052f0df74e8c61d16040f05878684a44630f9102384f0c650620a8a9618c37a41fd20be49218c2c941eca09549418c2a1c1b0e04ab05d58129c144e2d4093e8cba4409fa2dd107fe8100c1e9e3cd096e8cfb44317e04fb075583f1c1ba60e5306ef4fb466da20e8f1ec84db4608020e891e6883844303e37911aa04f34672a220d1027e83f4c23fa265105d18568241a30a2705d58361c7f2137518ec082bf24ea30e8b073b835dc16ce0ee704fb8143c2ac22f9107254e54615160f8b0225812bc72420b5d0d7e4d9461ace0f809328c3dec150e1aef028683df244a30e8905e38289c09560bab07f58361c27613051872c8116415293f9185ae83df25f230f7302854de4623fa04b507e3846c4145933919950810b2472312b10df74f646139e051f054f8367c37de0d8705d58289c3e9e0dd29748c3abc4c8209a3155082fbc452132918fd483ec245233e1106d18258c08c628911b10856a251230401027e83f541c9e0e2f04df835fc317e0f7b027d812ac1d560e8707e3835f41efa0dd3055e8102c2be53e11957086b0460220e6306b78c8425423) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4371fa44dfb6724a372505c64efb616660f3302854cfb61402110104c44f7b64a620ffe96f6c2804092e0a9705b383b9c082e0ae706b883ac41f0136ed9b1883cba4ddb0ecf07f7837bc151e096f16764f3b60a3a2bac9676c13bc17a2051d04c48aeb413c20fe11f988359c1ece0ae704f382f9c16ce04e707738379c1fce051704cb83c5c08ee0a97028782edc1eee1309076483c742482041507458f7e4174a0da5050482a241c520ddd059e835f41c9604bd07b983972575b21ad082884c24092e0a9705b383b9c1fae0ae706bb8cab2435b0417070b82d9c1dce0d67073b810dc655b12410f2948ab61d720ab9020c83fa42ba124ad85458c43435920eb9025582fa4178e36a905e983f4c308204931e1648cb6162a2e2d12828bc2414a60bd305e388a2409560a59168c4b8b61516098b16048e7c41b560a5907cd82ae2785b254907e58b7c2685b38390785490b613d2310d075c4a0b61fd6051b0255811ac178e0da705e98e9d41fa52bcd85c28274413f123cd8744836241392240d029282a941e4a0b5d021e827bc135e0ecf05b78262412de0fef06f782a3c08de0a6f07b783bcc7e9a30cd876483c245a993f4d824b82a5c1d2e0b67077383f9c13ee0d7705878d6325a9b098907458963414e60473118682d9c13ee3d8d0273811dc5f1a124106bb82ddc1dce0de7054b8143c176e0ec9072583c7408fa0e5c97c6cb8e4440a050f05fa83b9c12ba0db7078e4f63612ee0e0f1ac6c49045c71258d84c48885413ee0df705b38139c092e09b707db839dc25de2a0d1186813dc1d920f1d04ae84904097a0fbd02a5877a41afa0aef1e188266412ea0a1307a148c3615fa09b707db839dc1e3a1c9304ae4a43612f60e4c9886c366c1f3604ab06d583e1c094e04270fb84a83613122ee507454883609fa0e93050186684138d240d8f5482a2c16ba043d07b783b3c16de09af04b783fbc13de0def0547835f463ea0bd307e982f2c530a3f8498fac2a2c178e0fc702138289c09560eab06d582eac1e560feb029d8129c35920f1b07cd83aec175e0eb9055c82e145cea0abd021582bbc12aa0ef5070e8139408de0ba5139a8fcc4724a372515a24b9d615160a4b06f28c4a274eb04fd05458366c6d520eb905c1881d413160fcb05e58d12442512075854588aa414952fb58200813f44b6a096906b48147c153e04b9120a8b2d26b6b0f230f44496d65c2a3eb5029283bbc1cde2b549f5ac3b3c756a0eef07378f562756b09ef04b7826bc1fde0b6f199a4b2d615160d9b07cd812ac1b560987021383df416fa25f907e949cd617ce1a31169c4acd617260bd2999ac3bbc1cde0e8904c48ad54154a0f2506f782a3c08de0a6f1caa829cc1de60ab3122c83f7417ba0ddd14ca813bc16fa04bd0934812ac14f60e0705e382f4c1fa63419050983a9c1b4e0dab02358101c148e051b058e8608416920f6f029483af40a3a0aef077a8687416ce0997079b8c3541d920a971ba48589a61ab0fe50734837441c520f2d077882cd417392b558f5483df416fa0a8b148c8941443ca12689caac3a241516245907ee82f74532a0b7d025e849a409560a7b05e382f4c68320bcb07538369c4a0a0dab023583c94148e051b05378608416920ef307b783af4442a0aef04fb83bd42c3929958200813f415160a8707438261c1b0e1ea90b24812ac1d560dab05d582a941e4a3bc904cd83fec094e0deb028383e6c144e0efd058e8292c17a60fd305298260c17060d83025c82e741db20e0107f84b8561d120b8907c48d052742b0e7705078490421c12215828582c2c165631b09a0ac10f448b1241586cd83e6c09560dab02538261c084e200505e949f9609fa098706c3836ac17560e7b05138ec626bcb04fd12748280c17a6185107c34879609560bcb0a104bb96092e0a0f1f5c84bba75cb0eb9055c89b24080122e58de884884143a2ec89a72c28841d0124e582008388415e928e590f48100261cb0afd133289d9436622be906dc49d9608ae0e5705b383b9c092e0e170a814b59609ba0e1d077a8aa14650a292498b2c2a5c1dce0ae706bb8ebe470e12665873b835dc54cb0b6707738105c152e15029632c147448c9346585de8392a48cb0a0107c2828443c420e7706bb83ddc16ce0ee707f38105c152e0be709848b69616e21b4117924969614020989057e83a2c1f020f67057382f9c09ce0ee707f3811dc152e0f770764882941e6604b3022e826a412b920a5857e837bc16052f25876883e026e4b09890920839dc1aee0b6707738105c152e224904d883b22724b3c4504c44a49614020afd05c683f5c086e0a37071b82d9c1dce0de707f38125c1f2e0a0f070b83fdc1aae13090ab0835c41b720f0b05d082a8c1fb12bc5858c8146427c123c5827e82a2c13160515055e8f0c475b2048309e34871668f20f8c9f62c2bf41fae0a37071b82d9c1bce0fe7058b826dc1f6e0e77050783fdc1aae0f1d0ab086cc41b722eb91e9c8122a768b0ef515a2c262415fa0e8b06a983874550a0fd705b38125c136e0fb7057b88e141d920f1d07de8117409460e2b04a94f1161fae043705b383b9c092e0e17076484c2448d13f85854589fe417960f07128288aa4095636a891c2c2624092e0ab7076483ef413620aec94c2c2e4c4552250490c2c3ef41ed93e85850c83a025d0b0ef308f6847ac32d628849542c387462f1328587eb838dc16ce0fe706b3839dc1aae2885850082bf41f0a1b3106dc8376413b213cc9d82c129c1d4e04ab06d58276c15b616fc9a82c2d541d89250585458292c094e0ea70255836ac178e0a470ad88daa41fa62b4912a44881615fa0a73108c4b0161cf60a8c9a02c55841c152405827e8374c15860fd29802c404c08012005854583df416fa053d0ed449fe615160bcb06de4afe623da313106d748fe6259a0dae9efcc47b47e612df99cfc8358c1edd25f987a5849a273f30daf04d7837bc12de3af907d2847b26df30e6f0777877c275f330b105004abe614020ef5022e825741f7a09a10544493e61fde) (ReplayFast.packedGroup 6 0xe8c9605cd8cc53e62b4504d883ef41ec60ee30920896943fe6097693f9c10041d120e5315088fb4c1c820a411cf9881cc169139f38772864a253e7098907648cfb41fea3d5c9779c420415de3e33169982f1c1f8e04ab0755825ec1e360fa70526882ca51e70b4d1eb188e4415de0e1d15b982ebc170a227295b9c3a2465660d891e294f5ce0a4a04d506d283e94174a0a6f06d7811bc50e60baf1e718f3b447220aef070e889ce63860ef507718b34c703a0ad105b84a1ce6f260f9907d7481ce1d1204fd05458b4cc44a20ebd05e383f7409561d8307dd825ec13f604a7053383ca4149a0a4b0229828ac08da0a2318024aace1ba21d029959c8e441526184105ee8bd8c178e0fc71ee9835f261670b6705eb482ce1ae20b7107e8826444e62049304f283f7444a2114307654b4ce1fa60b1307e982f4c0926045305c9895227c670e891fe987c0a6c6709890768839d41ce209b107648125c152e0b67077383f5c1aee124107c6480ce29420bd29fe9c13f41efa2723029e83f4c17a611970589874827ba704ab0755849a412f604fb07d3827941c9a18ee9f69c10041d0211a107b049b4e36b6048a9d69c13f415160a0312a4887941f0d2cd3850082bf45bda2b5305b38359c0a6e0ab7073b83e040a9a35b505814ad4e1312041707eb835c416e20e8d04d882644166a0ec915298274415260bae9b29c10042bd234e51bc94a94e1fa62c69098e82f1a78a70e8908f88610415260b4905e3838f41aa204ab14868f1a26f27310d04f483ce27727095305b64ae4e7d8a2e8510e28a4927b270f2b04d583eac09560dab02358ab8a63270a01057e836e4578a0bb89b49c3cac13560fab0255836ac08d60bc71649c3a9c0a8e249387e989d8c17a52893879d842a41d752093966182ffa7e2738c317214bc4e16de3713854782e141d5e096f04f783fbc1bde04ef1909810e442260fa115b188fe242270fa516218a84c4e460bd3072983eba5427201305774c84e1b5e2fb512d183e841ede34591e764e04e150e0bc71ff183df24027252309104ff8e15160fd305e983d2c67c53be385e983e4c1f5d33e399d482a2c13160bcb1de482df24bc70b71050b8139c096e0b2d02968284c1bba1afd07e94eb8e0a3a38a29571c2f1c1d4e05470f0c4f38e1fde0baf027782e1479da28e387d08fa0c47f120e385e98fd8e3c3227f897b1c2f747ac60f7c93b1c13f44ed20a8a95b1c2d744cc62e1915314f58e09fa0a8b05438361c09560bab07c38129c144e0fd313b482f4a4cc70bdd0d7e8fba254c704fd05be83df41fba043d1cc1849a409560a7b04e382f1c1fa60bd307498d0641dfa0d83055382c341d560bad023d893924b473e8305ae89d0c1e5609ab1891812ac1b560a8713ac4ea8e150e0d87025582eac1f0e04a7051387862494709a316fc4e28e170a2bac9451c286c614729490ad84828e16ce0de707fb8e8526e4709e5196c49c8e144e18b10d214ac8e2ad215b09991c3f0409612323874482a2c0a7a27a89a91c3c540a09252398b284c2272470e85116c4a48e1e6a0b0c9891c3a2409fa0a8b079582aac135604ab0755836ac14f60a8704e382f1c08f60a1b075383df416fa0ed307a58292c137a0abd05a4838f41d260efd06c18d70e49ca0b0c92e1c28f4377939c3826e8f7e253870e1d18e1c28041dea04dd15428e0746fda0fd7073482d9c5ed2374305b84b30e1f4a0f8505088b59271870f77133283f9c17ce3af89fa1c26142b623e829ba1c13446ca1274391648a50a7687274905e8826c414f233ed0b9881054579a099306cc4a50e17da0d631f414850e1ace2a6505734b90e435a12210984839a4152e3925077382b9c3ca52c43820b84d8c16ce0e771ba84a10e09fa0d7f0d6086ac414052f838744828f41c7a254904de82d2267071e210dd08c4c27b070a01057e8283c285a050e9cc1c13f45c320b7d164c849a27d072fb506ae839bc1d5e0eef11e6827bc140209af146e81494132a0aa5079288ef4169a239106f783b3c1fde0b6f04b782a3c14de046f057783bcc65fa047305ae82f741ede2735077a8fd3455fa300305b3827dc5ffa3d8d02048139c1f0204770244887f260070e8b05078d19434392ffd8500829f4132e0a7704fb83cf47b1a04e7023b84c24296221fd0244813441f0121fd97c68257424820f1d05bb8379c176d2afd98668262265fb267d15ae89cd41dea3f4d110a827dc1bee0b670273826dc1f6e09d7050082624343a0f1d05ee812f41f7a095d06be83b240912164907f283e04175e0e990762499f61402098905ae83dbc4e6a0ef51fa68885413ee0b6704db83edc343a0f1d07de825741d920489020483e02677b04e707b348ef61d1221dd0a548c43423e20b490294810041402098906f783b3c1fde0b6f04b782a3c09de046f15ae814744e6a3f3110d68fd341d92130906e8839c41fa20faf0f0482f1c1f8e04ab075583cac17d6049b05ad83e1c094e0d5b1a1e83af424d20aef1dee83ac425120f81022c8a4c2687b0a8b06be83aa41fba050905258760c08b20a53094482bba77bb04fd07c98280c17d222d90202812e26bbb0bd307e983ebc53bb04fd08b482a2a43bb096f0767837bc1fde0b6f0547813bc08de0baf15ae81474170a2bad139a8fcc251bb0e890f54892b4505a0b49029482ebc46ba2b5d85ae83dba66bb0d9305e948d7616de3a5c9eaec2bf4092e0a9705b383b9c1fae09f706bb849041b1a048b02a18589a74bb0b85137682d3470ba245d025688cb413bd245d9298811fa70bb3e9d06f78de747bda04ad119683cfa6f3b339d1b76812b4465a0fce99cec2a3c733a0e6910ce838741dea37ec9ccec86741c3a0ef5160e486764a620aee9f4ec2bf41d1609e107f083b3c151e3f3119f68359c13a2041505b38135c1fde2f1d07f18104c17f12f1d853e8fcc467da0d6705f3839a413a2041505b383f9c0a2e0997053b83ddc24823df905d2828241c520ddd079e835f40a9609bd12824b0766fda09d105b88e076082e0e1705b383b9c1cee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a97824782b3c16912297820083a24578e0455052a82e5463ce0511058883c441c92054905808112409fa2017077e82a2c1d6a3c1705be8e21c17a634191e2d82f2c154e04ab0755829ec090e0b0d05d6836f2782f0a8704c38ea8c4fca04ab06d583eec5eb520179af382a1c1b0e04ab05d583e1c094e0a2707e982f4c53ba0f8e9af3c3df416fa0fdd11fd8801a63cf0acf027e82a2c6cce236706c586b0450860a8707438261c1b0e04ab0755836ac17560f8706e3839ec144e0fd305e983f0c524633c7074948d9e1cde2567140c878241f5d25679bad8fba47ac60bc70d7e82df409563c269b33c3a2409fa0a8b077e8a69c4fca1ac107be82df4734e0b1312e383f4c12ca0bc707e38109c47d204ab0755836ac4b860b6b06ad839ec6a4e0a8c9cd3c39bc56c529a7989382c4c1fa60bc707e38109c144e04ab0755836ac17560f2b07f583eec16d60d5b073d8361c51ca1ac107be82df41cde0e89027e8f8cc4b8624e505868d49e08860db5077c83f241ea13127961382f1c144e04ab05d58361c35820f7d05be839bc784f25c31bad4b09e1fa611fd1413839bc6eb52827874482a2c15ba09dd0d6083a1c1d560507178c4af1e1dde35c699e3c13f416260a0307c9828fa6b8f0e6f1b634971e09fa0b1307e986a84084e044306d58b0126d8f3ac71363c2a141f5d3ac796238123c159e35471fa382f1c144e1afd025582eac52323d1909984fd1e09fa0fd305e98fba41786375b0a5482c4c09263ad305be4d51e09fa0a8b07d4877c43b7a0a1b028d8372c17860dab02358520c148e0da70b3483f4a588f04fd05678941c1dfa0eb502478daec4d0e358707e98384c162623871cc38dd6a470f3aa30ce7877c46e95358785e388aec503139878ef883fac083604ab0755829ec08f635c29343cb864151a0a7b025583fac1f0e04a70ef88956a490f0fdd0ecc4e21e15160bc70213812ac1b560fbb073d82c3415ea273104c583f7459b60eb307098b0824a0f04010744813f4797631db07678c01c17ba3d63149183cd46d76097d070883c4475a60bcd07e1880cc09f5300782478a7ea400f0f8f0e0482f4c178e04ab05ad83c1c36060dbc91fdc13f44e62119702558280c178e2b3494fdc10041d1204fd135d852a423e228931886857a43be2374b19ad83df416fa35e5140c83774087a0fd305e9878241692398305098d0641f860423029482aa416520fa1055382c3412aa0eab059a826d41eca0fdb07408109417820e1f04ef82dbc5b763dbb056a837bc13de0a8f07f7829bc1b5e0aef0237813bc4cca375118724f6ee1c7e35ba96ddc3e141f3d35bb850082624087e0fdf050e88b9409220e9112f14daee4f363e5a935dc916c77920fd31cd88a98a457729b10ef84f2ee1fba38bb07878263c6c7538bb8d7e8ed641fa604931d9d812ac1fd61df11bad4ecee150e381304be83ea43be2041b050d8146c1d560dab02358121c148e0da710714d8ee40760fa90247877c435fa0feb020d8286c0a3604ab0755836ac08d638da901dc13f41efa3e5b05438361c295204ab05d583e1c144e0a0305e983e4c1f1e2f1305d74c76e09fa0a8b053d839ec09560dab07c38129c084e0a0319ae8292a59b70a8b07ca82b2c1ef938db85438121c148e0da71071825f25eb70e7b1ae14dd6e175e0b6f04d783b3c6e25335b91648eb9246b72c6508a94f56e1c7a0a2896adc354c1c3a3b9292adc2d7454c628190fb84c56e177a0f73022e4f96e16ba2f62972dc3dbc151e0acf0767826bc16de28e310a54f16e1e0e0f8702538fd8a48b70e9311068cea41b8e0d9310194fe6e53160ab897cdc3df45f060b7c93cdcf66c3be13b9b87ee810f41496049505a44f66e1fd60a1b028d812ac1b56046b05e38291c1b4e29aa974dc105c1dae350509104ea6e1402098912328788417fe0e7706bb83ddc16ce0ee707f38105c152e0be706b882dc41d6209b10fb04cc6e17d20b13079c8274c080a0f78928dc7ea47d05391b827e83e4c1c0a0a05050182fa41ef21451079c4e86e09fa0a8b07f58286c0a3604ab06d5811ac178e2beb05238369c14b22feb85258280c14a60b1304e94afae1b360f3b05e3886ac1e712deb9a2c8d92a6bd70a8b04f48ff2c48620479028a8e48c14952eeb826a82e941b4a0def0237829bc16de0fef13b5813bc4ad6041705b38359c7c560f6f1f98814747755276b86f68fa0c1f42356b07b78f5cc1aba2f629ab5cd52c4e85256b933583dbc17da294313a183e847b2612210577499ae141a051d13d582ebc20a228e304f083f847e6209ed06b382bbc16ce2bab17d5c2e5c09ae3b4293d5cff2c1f5d3bab826e886b257570b5707ab82d9c1dce041705738fcc4210139ab84f08cfb253570ded1be5876f24357095504f282fa41af21c0904e94eaae080204a707538ec1409560dab05f88366c135622689455c10041572287105e288b2408423ed29395c25541e7604bb055d812ac1d560dab07958116c09b60d5b06ed83e6c6c553e2b85f68c0ac4b45362b8200827a41e7225b1075c83a041c820a4119a582de4148a0f99023c4c0ae17da15e913a14ff2e1c2a0f990b384df2e4ec60fd293e5c26241cee097706bb8b82c4cca0b67027383b9c1d620ed507eb83adc152e0e710746837441c5a218507644cb2e13123f4d123c83b2426120b671559827dc13aa36389065c3a2c32d626d30e934dd2e1d120f7d05be810f43b61334b84f483d1246972da505004f52e092609e5057c4d52e13560fab15b4836ac08d62c9290a5c283412de09ef1b25c3fbc1bde2b8b076a84c24092e0a9705b383b9c1fae0ae706bb89e2c47220aef070e8de2e248231c293c5c13bc0a3a32ac95c5cf5cc51e604ef1e7181474435a14a908f88c62a5317332302004c62e5de609d506aa83e141b5e0faf1f4187824178e0fc7025583aac12f609fb078d82934140227f3057783bd458160dd1073883ac45c16124105c6847b41fae0f8105b38110448f2046f05528d94a5c170a01073b83ddc16ce0fe707eb82f9c3212) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb15115f5260653de040105459920438120a4b05f48129c09560d6b06cd8256c85020b9515f583ae44b62040508688290409f1428182008e93c1ef20405025c82904797e0f50b240c2794d102046f055289caad1030989165f83d246ffd5081827e82a2c1fd60a1b028d812ac1b56046b05d38291c1b4e0a03143f8292ad603098915ff8124c1626650114f79e80474362cbf055283d246ffe046eb280c2a2c132a0b15078a8292c4a9204a705538296409560eab06cd813ac1eb60f39055c825e45316214ebd00c13f453de50010501895241f0e044702a3812ac1d56046b058d8366c09d60a9b07ad8399c1f56309f183f825e4451d5001852c8effc08de27ff02948dffe68b232ca93ffc8afc1d113bff8552859c257ff0e89027e82bf4151609d305e383f1c084e0a27025583aac1b560bab079583dac1fd6049b05ad83e1c1e8e04a7053383c6c1ab60b4707d383e6c1d76203f19df8280c1e060be9183f8362450fe0a4b09348c27c14560417070b839cc16ce0ee7073b8283c086e0bf70581855841c1609f5055982634166a0a42943fc2794490d307f820083a241692254f074081164090a298b025c4cefe1d120a8b026182964090a050507e88c0fc172a0f250552829bc08de293f1a5f8292c613e22bf85a48f2fe13922cbf9a2c8ed12697f04010744826240a960fdd076582acc6cde13090738826441ba20ef90764837a40a520e8105a482f0472dd293f857e8105c1c2e0b670773839dc141e043705fb82c0c2ac20a7505398382c131a0e7305ba82c8a607f28b104aa480fe08020e89027e82a2c1d2a0995070a82c541e2a3d4f1d57829bc16920a4b1610811bc4a9e054b124382acc1d020a031b3782f0408b21309094482ae472de0e21020b8385c16460b670773839cc141e0bf71a024ad7e15a604d307d18398c159e04ef172f877c414360dab0523835bc2b612e5f857783a2409fa0a8b06b78280c1f0e044705238391c0a8e04ab0755836ac1756046b058d8256c1e760dbb07038149c174e0a9b07ad8399c14360ea7050383eac63de29ef104f8292c613e0b490772810f44a9e0955023a82a940a720bb30aa183be2613f0529108f4827e0a9609e507ee83b2c12aa0ab30792814e41c720a6f077c812146cde099107e884c241ce1211f84de828ac1ce6221f024b82d9c1fae345914a74887e08020a0104c484c2479b20ec906aa837441ce20fd1075884a241d520b9907cc811641c120a6f07408389408823fcf06eb4a7be68b221ac98f7c10041d120e8b074a83854162a0f151ea7829bc1692254912a78152c516e0ecb0740811bc15660bc1022c8d9bc261212891cb78105c1c2e0b6707738283c17ee2c6e9cb7c39c413221b891cf983ba41de2346e9b37c3a2c092e0e9705b383f9c13ee0b0f1637c5584641d346f874584c2479b22e9b04ea82d5416ce0ec505078275c1c9604e70279837dc1c153daf8920839dc16ce041717574e6be09fa0a8b04aa8a93c13ca2fea9757c2bbc09de345918574eabe151609e917e78eaac1496049307ee826cc584228af9c8d8274a615f0ef513e5482be1b2a0f95073e877c41fd6041b050d812ac1d560dab07358366c13b60dbb070383f6c13560407052388ab4439e22ce9d17c10e41f4a09ef1617488be36063d4b05254b0be4d8e0bef1217c123c1dde0e6f06b783abc6d1d3fcf99de83e025f9f0f8705238391c0a8e04ab06d582eac08d60d9b04ad8276c14b60edb07d58d8aa439f0401027e828e41442095907b08280c1c823f969167ca2ac1e72287102a2839144c9e19429467c3e1c148e05470255836ac08d60aeb050d83eac70d1334f9f418da4c3f513d4f87448ee6c1515354f9f428280a4a9f09f107288e7ca529f0b8d0fc088c3a429f0f93052c82c125c9f0be90589813e24c9f220f027e4e93e17d217889527c29641f261d3115f54f13e16ba2c4f914b82e8c14c638b107c38291c09560dab05438286c6b2d278f99c783dbc17da2d9699c7c3dbc17da0ba305318e2c41f0e0a470255836ac150e0a1b05ae8d65a6d1f0a0d1e0783bb413da0ded1c4748a3e08020a530d818d48c0a4204b09c47cec3c3c42338306bb83b9c152e0f8509848ea6a761f0f85050881374646d230f857e827d41bea0b031487864c41ced290f850082bf41cea0a750fd04b83e086e39250773839a41c2e2ab29907c77441c15220f8221811d2781f0be318eb8c2dc169a3a7706ae828445fee2e3116db4bfde1526051307898fddc13e613c7026182ebc6a6e11ed06c28abdc1b1a0ff50e308f60c1772156104ab848b441952af79c7b82ee463260519058c839dc61660d749c7bc2bf408ae09571cbb8749a7eef3d63172d82b3c175e11ed05ee836141afa34b91d69811bc52ee3be29cbbc150c4145297785e383f1c09560eab093483c6c6f6d2677851e8dc8a74ef0a8b17b182b3c6b6e0bdd07be82a1c09560f8702538299c23820a4b1a2c8aeda6f6f04e50528837c47ab52bb795fc8b6dc478a2e8505374b6de59860aee9adbc13f41516098b051e83c4c3ffa0f7d12028b8c4150e0e87025583aac12f60f87027d8393414060e8306e64a2de1fba2736985bc13bc68b211ed15fc8d4dc766d273784d98dc8a766f0f85028e886b43f021627098488d2a6a6f0afd074583f5c146e343705b38379c13aa0e77050783fdc6872048a991bc28044126051d08f68ae4a686f0afd07eb828dc1c6e0b6706f383f9c162e09b707db839dc141e0ff706ab83c742ac2048b05dc836e45d723d3898ebc3a2417520fa90234836541f2a0a1117cb82b3c16920feb020d8286c1c36051b025583aac1b560bab023582f1c174e0dfb07338291c16f60da707c28895c149a0faf027788e5c0a3a3459166c886b47e260d71057783f4427312257962b8b59415dd2c578545886c416a60f130a5e8292c157a3ad89fcbc36cc15892f97856783a241692279b08f883e14472f04ef11ad82eba5b2f0b5d114b4d65e1d12319707d4811a4552d319787be82df4087a0fdd12a4826f41d12) (ReplayFast.packedGroup 5 0xdab023582f1c148e0da70ad88d772efc3096f04f78f13c8fc30a8f076783fbc1bde0daf07b783e94485d63e185b783fbc1d9e0def3db05b78616be095f05e78397cf3c165e1bdb0835bcf3c349e1114b8358c1b5d49e1bf708261414be09f311fc93b82fdc309f32f70d6b841ede4ee1a5308149409aa0ad505d28369496c15ae187d0836bc7d0615b107d18398c13460f8705238c76409560dab04ad83cec150e0a1b052d83a9c1efa345917cd8928c7bf2052505d2836944646046f0537893a46bd61992bdb0ce8bc1ade278eb5b0ce8bc1e3d4b618777836bc08de0bef0537839bc159e0d6f024782614a2c2656197758268c2b620f872730812ac8e420baea8b0c3bb413da0ded0577813bc68b25260a730c3e1c148e04ab06d58256c1e760a5b07538d7aa94c30eef3e30836baa4c32e0f10a18999465597c6184c282fbcc18253210757936841cde7fa10247835bcc0c20acf0ef88a28c4f35606185d78eb8c09dd7fa186ae82b3c091e0d6f1b7c82ebc6b0e0a1b028d836ac08d60a4706d3856c43c3224930577813bc083a5c40a6d0c39bc159e048f06b79fc8468b27ea130d082bbc09de74a1375058686669e28cf0ad85fa8629263d93128d5ba8615fa0e8b020e83bd494820fd7051b82d9c1bce09b707db839dc141e0ff7078e85584742a315b1a165d28613463e830fd483cac13560fab0255836ac08d60bc707538151c6bb97f2185d78b7ac170a09a30ad883e1c0956472185438d16479da04ef0df78a70c15dd53218757957041cde0d6f0b2493704e78247c105679288468b2048f0ef894484134641210237544862bd24bc11256504861f4615b107c38291c09560dab07bd82f1c174e0a5b06bd83a9cc5814a2187b2827a49f821df11a2c96f042b620f8705238391c09560dab05d583cec14b60ea7076d825546bd60a4519a58c5c47a9e0e9d07be53f0608020e89070882c4416f147c184ad98f041ab55bc18af4890b497831fa9172d5cf0613b60ddb31e0c12ac1d560f87025383f1c3f114dc1850d8c28c23e155c1852a82a941ade0acf0247839bc2c920db116f58268c1f4615b107c38291c09560dab04ad83dec178e0ba7052d835ec1d4e046f1a2c98b06b9820aef0ab3893e2b9830a8b0256839345ef20bdd054985df41afa0dcd06e981274179626770525583061dda09ed06f683fb4091e7a40a7a0c3e3c1516434107c38111c148e04ab0755836ac12b60f5b0753888ba86830a8b0ad8945041d2a0f1524a08124c16260a4b12a482a9c3fc2214ea4a0c2be4394228aea8a0c13f4549e0a0317278256c1ab604ab07558129c09760fc71cd75e9067b5e0e6f26209890294830f8d05c6829d4461d62418577813bc175e5c4185c2899946f154c4187d783abc56be0acf0277813f4bb020fa906ca83e5414aa1df107f58106c143604ab0755836ac1b36095b05e3813ac1eb60a47198d98e041ade0a02b1c0c3e4c14b23f9b02425760615de0e8906b79ac0414a60f5307c9942049302))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xafd1df683a2a91a32bab0777903441fde4c50a068c2e941b4a0e6f07f7837bc159e2eeb0ad893b841fc23f3104f08359c16ce041705cb8135c76860a6f023793984175d7551820083a241bde04810540838440a220b110724815241e9e04cf34488363ca0a2485115d593144174a0da525b0837bc1fc23f3104f08359c16ce041705cb8135c76867050a628c37bce8a350911f9882f9c1fce0f770920837bc7385485185c29c1469e820b8ea828c2b541cd20a69284883f8473556f9185f793e46ce220f6ebbc8c3ea408d20eef073782fbc13e6048f07449a8441d5e0acf06b783fbc17da0b4923f083dbc1fd60a1b2348812ac1b560d9b04d58291c9d22509105d28369408de20af053753a461f420ab9075c9aa441f5d4691874482b3c1ade2b22b548c100409fa0459052c8d53ac5230def277050a46150a0985070f828041312589105c081324155e5f1105e756246089e4890b448c37bc745d4891879f82f7cfe21509186f782834745e4a60bf88dbc441b5d5f1187679bc4612de0def1d1791c44ce230bed2e0851c461bde6b61077f82efc1cfe278eb988c123c8222043904c282dbcb2220acf06f7827cc151e0fef0767827bcbdc1591186f78253c1c5e052f05bf82bfccbc1411186f79984417aa094f029782bfcf6c2045eb308c2dbc151e63e106e79b782d4230e55024782dbc1d5e0e6f0777826bcc8215c11877782d741cde0eaf06b78b13ac8230d6f3bf082b3c3be20feb050d8146c0956) (ReplayFast.packedGroup 3 0x2af9077a835f41ee60af3025e8b56aea630acf06f783dbc13de423128488e8bca0a20525026a82e941b4a046f32b0829badc630a1d2718c2d34b06205250777839bc1ade0bef0757827ccf862278f050691f828463671123f05f0c61bde0aa527c8828341fde046f28488fcc468b22734ac18dde4413e66f9105069d5448fa20dd5056a84c24a0a2049705b3827dc09ba58d0a3e8c13f415160def27688100c08660a3302999a2441abe7451026a82e941b4a2bab314899b44157e0ebf07d082b7c13d2317106ed83aac17360b3907cc82cfa9da30d6f075794b448fc166d186f783f847e6209e106b382d9c082e2faaa968c37bc087248d1026a83fbca1223f3105f383f9c1eee12411a2c8f7e2b1a3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xacf06f783dbc13de4231172d8fcc4a0a23f4304d18f7e41ace0f6705738279c088e0a47029281354174a0da505b38139c1dce0de70755836ac3d52046f05378105c1e2e0eb7023b83bdc166e0bb707ad811ec1bf60a5b06bd939841f720baf2398813bc149a6e31028e82f4415de097107e88790c1f5d473186f782d3437de054d057783c7417ba) (ReplayFast.packedGroup 1 0x96f04d782a3c16de0bef214897ec41dda09ed06f683fb41d9e09ef0577938c409dd5fb1b50899c441d5e0db107778123c13e60ecf06b7839bce6220d5d07f79d4c41f42)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b12 : f 12 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [24, 65, 85, 86, 97, 106, 113, 128, 145, 152, 174, 193, 212, 215, 249] := by
    by_contra hno
    have : (pos 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 24 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h24, h65, h85, h86, h97, h106, h113, h128, h145, h152, h174, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b12 b32 b42 b43 b48 b53 b56 b64 b72 b76 b87 b96 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
