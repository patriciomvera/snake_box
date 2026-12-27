import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(48,true,true),(27,true,false),(31,false,true),(59,true,true),(31,true,true),(55,true,true),(59,false,false),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(27,true,false),(31,false,true),(59,true,true),(31,true,true),(55,true,true),(59,false,false),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(22,false,true),(48,true,true),(27,true,false),(31,false,true),(59,true,true),(31,true,true),(55,true,true),(59,false,false),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(22,false,false),(48,true,true),(27,true,false),(31,false,true),(59,true,true),(31,true,true),(55,true,true),(59,false,false),(7,false,true),(41,true,true),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 1171471))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113811198828687) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 97316510998665) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 1417261))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131404458746027))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702591025301))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802102669463))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362477601))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55530505150469) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 98530627489893313900199942))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 57730333745223))) (.fork (leaf 57730333745221) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (leaf 119311039013061) (.fork (leaf 128107668906181) (leaf 128107668971721))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 59929625468997) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121510062301381))) (.fork (leaf 130306155323589) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 61029271330887))) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 113813078204559)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 64327403610181) (leaf 64327672045637))) (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 122610110881943) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 142662397308512430324252824) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153)))) (.fork (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800657))) (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 53332287299617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482311)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 147498100659037338362216616) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489)))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695761)) (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 66528440393833) (leaf 66528306077785))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 16980599019))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4260105))))) (.fork (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4596271) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4456839))))) (.fork (.fork (.fork (leaf 4505991) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 4555191) (.fork (leaf 4473273) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4538839) (.fork (leaf 4424153) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4506087) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4588009) (.fork (leaf 4440557) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4424193) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 94569274638376) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 98967589650476))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 90719172731011) (leaf 83022322917507))) (.fork (leaf 43433863667727) (.fork (leaf 113810124955783) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 105014032031895) (leaf 55528357404677))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 56628003266567)))))) (.fork (.fork (.fork (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 57727112241189) (leaf 57727112241161)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 90673421238059478307602444) (leaf 129363770408739961713229964))) (.fork (leaf 34637770743847) (.fork (leaf 61026049777679) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943849737030778894) (leaf 140200686117023))) (.fork (leaf 127007486173319) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107668906121))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 122609573945543) (leaf 139639713815582235803861134)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804250415255) (leaf 142057860602721072089546902)) (.fork (leaf 53332690018385) (.fork (leaf 61029942616163) (leaf 57731273482279)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 148707174052606756505026732) (leaf 149311710749391465442230446))) (.fork (leaf 140204310323415) (.fork (leaf 8255135803) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4276535)) (.fork (leaf 4473223) (.fork (leaf 4407695) (leaf 4456855)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4522399))) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4506063)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 95667712540696) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 15772074038)) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 38387613732)))) (.fork (.fork (leaf 38521847846) (.fork (leaf 38790381618) (leaf 38924746820))) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39461732434))))) (.fork (.fork (.fork (leaf 39998783592) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195)))) (.fork (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 44297167421))) (.fork (leaf 5456447) (.fork (leaf 5489301) (leaf 5538459)))))) (.fork (.fork (.fork (.fork (leaf 5571231) (leaf 46176444995)) (.fork (leaf 5653161) (.fork (leaf 46981849669) (leaf 5735091)))) (.fork (.fork (leaf 5817021) (.fork (leaf 47787254343) (leaf 48458424905))) (.fork (leaf 5915337) (.fork (leaf 5997267) (leaf 6079197))))) (.fork (.fork (.fork (leaf 49935000141) (.fork (leaf 6161127) (leaf 6177513))) (.fork (leaf 6243057) (.fork (leaf 6259443) (leaf 6324987)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6406917) (leaf 6349397))) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 98))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩, ⟨(sz.scStep1C 6 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 8 1 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scCapC 17 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x57079741cba065c1a5d052ec04b838ba0c5d022e042ee005c1f9d07ce81e706e760b9c039d0ece836701677866702674033a1e9c0e9d034ec3538153a029d0e4e064ee049c089d004e87c703c76071c1b1d058e80c707477c1a380a3a091d008e0f0e83876061c1a1d050e808707077060e020e8207400383fdb07f603f686fb417d807dbc3bd81bda05ed0cf604f6c03d83dda0eed03760d76e0aec02ed0e76833b013b608ec00ed0fb683db01db7e1b6c0b6d01b6875b035b40adb0cb604b6805b43cd81cdb819b069b414da026c1c6d831b011b410da006c1fade0fac07ad0dd682eb00eb43b5b06d602d6866b41358035b87ab03ab40d5a1aac0aad80ab072b4195a04ac08adf00560f9683cb40e58365a0b2d80cb074b41a5a052c092dc02583c5a0e2d03160d16c1458045a1c2d06160216f0416001687f341f980f9b0de605e680f343b981b9b817306734139a01cc1ecd83b301b34359a0acc02cdfc3998199a04cd0466006687d360f4c074d0da682d300d370ea606a6815343298129b00a60f26839340c98349bc1498049a1c4d0626022682136004c1f8d07c681e306e3705c601c6876341b180b1b0cc604c6806343d181d1be068c1a8d054680a307234191b02460446802343e181e1b81c306c34161a030c1d0d834301434121a010c1e0de0e0c060d0d068283008361c0c0c0d02068203000370ffa07fa81fd437e817eb01fa0efa837d40be833ebf04fa00fa87bd41de80dea1af582bd00bd439ea0cf404f5c11e801ea1f7507ba03bac36e816ea03750eba06baf02ba0cba825d402e83cea0e75819d069d414ea02741c75c18e808ea0875003a0fdac1f680f6a1bb505da01daf876d036d40b6a19b409b500dac3d681d6a06b50d5a055ae02b41cb5065a812d022d600b41f35079a81cd06cd782cd00cd43a6a0d340535824d004d43c6a0e340635c3468146a02350e1a061ac0868106a00350fea07eaff03ea0dea82f5407a83baa0dd581750675413aa01d41ed5c1da80daa1ad5056a016ac39a819aa04d5046a006af0faa07aa81d5436a816aa03558755035540aaa19540955c02a83caa0e55032a0d2ac14a804aa1c55062a022af8215001543f2a0f9407950dcac1728072a1d9506ca02cae1994099500ca87a503a5606941a95054a80a507257832501254112a00941f1583c501c54362a0b140315c3a281a2a0515048a008ac3c281c2a06150d0a050afc0428382a0c15020a040a800561fe40fe503f286f902f9701f20ef2837940bc833cb04f200f287b941dc80dcbc35c815ca02e50e7206728139608e400e50fb283d901d970db205b280d943ac81acb02b20cb28259402c83ccbe0e6406650d3282990099438cb063202328219400c83f4b83e901e94374a0ba403a58769036940b4a19a409a5e01a41ea5075281a906a960aa402a50e528329012970452005287c941e480e4b0d92059280c943a481a4bf814902494024a1e240e250312c3448144a02250e120612e04240825001287f103f1607c41bc505e280f107717837101714338a09c401c50f62c1d880d8a1ac505620162e1cc40cc502628231003161f440f4503a286d102d17c06883a8a0d4502a204a2805161e440e45032286910291701220e22831140888108b00220fc283e140f08370bc1708070a1d8506c202c2c3308130a01850f420742e06841a85054280a1072160c8404850442802107c17e0f0407050d8282c100c143a0b068202828241402083c0b838101814340a0a040205870103014080a08040005e1ff80ff903fc86fe02fe407f30efc06fc817e433f013f3807e07be41df206f81af982be00be439f20cf804f9f047c007c87de41ef00ef21b7982de00de43af20d780579c32f012f201790f3c073cc0cf034f20a79013c0e3cf063c023c821e400f03f7307dc03dc86ee417700773876e036e40b7219b809b9806e07ae41d7206b81ab9ff055c015c872e41970097208b9802e07ce41e7207381b39c167006721d39069c029cc127002721e39071c031cf0d1c051c808e4387018720439820e000e43fb20fd807d9c37b017b203d90eec06ecc0bb033b209d900ec0f6cf83b601b6435b20ad802d90e6cc19b009b208d9006c0face0f5807590dac82d600d661d580d5902ac8656025678056079641cb206581a5982960096438b20c580459c10b000b21f9907cc03ccc3730173203990ecc06ccfc0b303332099900cc0f4c83a6606981a99054c80a607267064c024c8226401303e33078c038c86c6416300633c3a301a320519048c008c878660e1806190d0c8286008670e0c060c81064103000330ff407f481fa437d017d3e03e81de906f4817a067a413d300f40f7483ba40dd035d382ba00ba439d20ce804e9823a003a43ed20f680769e1b680b6901b4875a035a60568196904b4805a079a707340334869a414d004d30e340634811a410d000d3f87ea03ea40f521ba80ba901d4c3b501b5205a90cd404d4e01a81ea9075481aa06aa60aa802a90e54832a012a7822a002a43e520f2807290d94c165006521d2906940294e092801290f14838a018a61a280a290114870a030a7c0850105200290fe407e481f261bc80bc901e487720372702e40ce48272403903d930764036486b2415900593c3990199204c904640064c3e901e9207490da405a4e03481d4906a481520252601481e490724819206927e0a4802490e24831201124109300240fc483e240f10371382e200e243b120d88058986620262403121e880e89e06881a89054480a207224191302440444802243e101e1381c206c24161203081d09834201424121201081e09f0704030486824141004121c09830201024101200081ff1c1fe00fe21bf105f801f8c3be01be205f10cf804f8f00f80f7883bc40de035e305780178873c419e009e3823c003c43ee20f70077186dc02dc406e21d700d71fe0570197104b8805c079c41ce303380d38829c404e038e3831c011c410e200701fb183ec01ec437620bb003b1e1db00db102d8866c026c403630f58075881ac43560156380ac072c4196204b008b1802c07cc41e6207301b31f05980198874c41a600a620931804c078c41c6206301a31c146004621c3106180218c106000621fd107e803e8f0de805e880f443ba01ba302e80ce88274403a03da383b401b4435a20ad002d187340334409a208d000d1f87d403d440ea21b500b5101a8c3aa01aa205510ca804a8e01501e5107288194069460a5002510e288314011478214001443f220f9007910dc8c172007221d9106c802c8e1990099100c887a403a4606901a91054880a407247c19200922089100480f8883c4607101b11058880c407447068802888244402203c23070803088684414200423c38201822041104080008c3fc01fc207e10df005f0e03e01de106f081780678609e001e10f7083b801b87f0d70057080b8439c019c204e18238003843ec20f600761c36c016c203610eb006b0c0ac032c2096100b00f30f073003308698414c004c21c6183180118410c200601fa1c1f400f421ba105d001d0c3b401b4205a10cd004d0f806807a841d4206a01aa10550c054039420ca102500450e00a01f21079081c806c860b2003210e908348014878248004843c420e20062186880288404421c200c21c0840104200210fe007e0c0f8037820bc101e00ee0fc1b800b8219c104e000e087b060ec006c10d6082b000b070e60066081304118001830fa007a081d0436801683c06803a820d4102a004a0805061e400e41032086900290701200e20831040880108300200fc083e040f003703e0b8003810ec0836001604330304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd9046f8307c79321ddb05ed85c2c11160b0b0f3582e042fe22fa0994cc239c3b7617fa9e4cc2ef43e26171305d182d8c2efa1f8304018339c3c8a17bb0fa349c661002095b05ad87d6c2e160a8b04c5856ac16361ddb048d87a2c2e260b8105b18f06415be0d4d05768237c10ea2f609e0cc2f8c127a1f2d055c823e418b216050fb785b44160a09ed0f228769c57d31dbb0ba34cfa6180230e90620878c418e20bb10f7685bb4172208df056f8fc4417b6088b0ed582ae469d222e984c38e90459d31dbb05034d3a611f20c590b028c9a43edd30e99fa087bb42dda08df056f8fc443bb6170b04b5896a246d30c0105de87d143ede29611934831042cf61e7b0b738a82413f21ef90b6c85ae410053269841482ae43c621ef905d88a82419a208e70573876ec10f617fb0f0382f24775309890fd44aea63ec6177c99d4c7d4411a21f6f046f87d14628125a98add859ec3b761e7b0bfd8261c2dce0bc9150485c246ac21ef89954c300415f61efb1040876ec10f615bb04738201c170e2a0905e485f243df215c10b508310266533a2116e0831027a530c9d12088de243e8a1ed50fb78bf2416da176d0fb68e74415be08df0baf82bec3df616d11040876ec10f60ad9047382e1c67c22a090f7c4bf262f3a2bc90baf49f262efa090304894af2610020c011e248f9242e160b0b0465825ac17020a41053a85a3418360a1b044582a2c1b160a4b0ed58296c3b7a1f5d046f835442da227d111a482bec3df61dbb043d856ec170e3971062048d2618020bb10f18831042b7616890edd8d58442930987047c4f92610360adb0eed85a3451a217b5063a8298c12253c4984008256c3eb6170b04c58206c3d1637f09024c76ec11ce2a0897c4c5cc415bd378984008922414820b81058587a2c2e16098b0625856ac10361ddb0fad8da242e2632711c084da262eda1f6d1ce8879442ebe2081062c82b642c0a1f6e9244c3004177a2871057d87bec3b76087b0add8239c170e0d2706208e8241ada0b6d0fb682b7c2ebe0c0d10408a824189a1ef905c1898262b7208029d04cf02470212a0985de82c8c1a4608029e04c20044fe22af10b898776c2fb6170b054582c2c143637f1904882e024fe3080104ad87d6c2e16098b0ad58206c15b61ddb0f4585a343e260b810560821d42cea1f410b028298a55e3080105de8c9c410360c1b050d85c2c11160a8b05858362c14961dab0bed82e0450221f13053a8a5c42efa1f83040187a0c72e30ab9047c4a5c6177a0c03058185e8c1746080306a88330c53c208f89938c20042d1a0a8d10388290c170216750bbe4a1c673a225b09838c2bb44d012071858587a2c2e16098b040d8776c3eb60a8d0b8987c4c14860d030bbe496c610023bd1055c85e742ebe38b1053a82e0416161e8b0b858262c10361ddb0fad8d2c651a217129258c776c2e2538b18400834342d1a081b060d8286c2e16088b054582c2c3c36095b06c5876ac2e3617db05c085c4c3e261e3105d8831c4172227d1047c82e1c10f617a7121882b7c1a9a26e09218c2f8c127a1f2d0fb1827b42efa16d10bd187dba4fa30c5914f04ef4618020c410add859ec3b761e7b04c385b9c5da139d186b682db42eda0adf13408237a5da3080117a882e0416161e8b0b858262c10361ddb0fad85c4c702228d18b4682a3418ea0a430bbe4bd4610020bbd11488fe4411f20c590f418200c3f060d230baf829d42d1a081b060d8286c2e16088b054582a6c12b60d8b0ed58366c2fb615ed0bbe8a7843e26090305a0878727f230bbd061c8330c10060c03059185d7c14ea168d040d8286c2e160a8b0465825ac12b617db0b4485df42e260c4304328ca461972169e9148c27e43df20c591b0882ec47622179d0baf8824614ea168c9f88c5c4c3e261f6305d185df276230bbd040d8286c2e160a8b04ad85f6c2e2617310b5c82b7c10061f63060185df26c230b910bce85d7c14ea168d060d8222c1b161dab14f0490462c4638118bce85d7a50230c01057d87bec3b76087b0add82e1c18822be1855c87be267c30c010b9882ae417620c41057d8e7863b7615ba94f0c5b042fe20c1f066c87dbc3e8a16049370c3004130e0b870edd821ec2b761efb0620824c418e20bb1057682e4411be2f618fae877326ec30bc3041185df276c308290fa885f041762080916b0c34c43f513561861c832e43b4a169e94b0c30041052098705c385e1c3b76087b053d856ec140e1efb06038e904179217c90620820243ea220618fd48fe8610320bb097d0c316419b227a18b128307a77431fc905998317414ba09bc9ed0c20043c22091118808231472420b8105858322c3d16170b05458262c11561ddb0be587d6c464227210fb68248c514317130f898bc8416060b789790c5df42c860d789390c7f24166609b30ad982aa246431fc90bdf85d7c1551352185de87a0c3fb139218400832d4156a1e5f061f8d0046c82170b040d4e886180220210be48201c180e087b053d87bec164e0a7104e08593240430c010f608770414e22cc10b264ef0610520a71063882b442c621fa896e0c300475820bc904038301c10f60a7b0f7d82c9c18e20aa105264eb06180208a10f5088b0618e20a4d1660c7bec6983087b06934930618020afb0bfd831c411420bc89fa0c56ec3f761dbb043d82bec2ff61e0711a0c2f242f9208290538831c42ed208190fd44c5062eda0c630f894f9063dda1f750b264d9063eda092306464e9061802082905c385e1c10f60a7b0f7d8301c179217c9045082624176217690fd44de06180215bb062385d1c18820bf90edc878c41489358185de85fec3ff61dbb0bdd8239c16f60803057a85f024d030c010414831c414e2093105988b20611a20ad11240c31043f521fbb1840c21ec3c0d208185de82bec3df61dbb043d8239c170e09f9047c8330c164608029a80c3004105216910f4882ec2620308010fe4876bc2f5e166f05c082aa419163201854585f2a44031fc90fb7857bc15513401840087f2416161dcb05c082cfc1551) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d7906824e0b611160d5a9416c3004177a0ab9065c831042d3e167b0f3d85b9c10060c03121a89d14648935cd862c8cde418c6369504458332c1ad60c1b04ed82f6c2c7639449566c8034599a16b9055c8bf52599b3d8d0b6887d4419a2274d057d876ec18022f4d8add82ae41881274d8600820a417c6093d0b4282ae42d720cb9062085a7c2b761fbb0edd821ec130e1da705f38781c13f217230fd48300c1a6224351922831c42e160d5b04f68776c1476088b0f9685c4c126609db062187b8a7b1b310d18c682ec42d7208450698893d2631b082905de85ccc15f616fb0f7d876ec2f76087b050387c1c11ce0d1705bd8251c170e09f906618200c2d060c830be082a14110a16c90404857543d2a1fa90539821147269290d86418200a621b0c0105de82f8c157216b90620856ec3b760afb04c38791c17ce0bb104fc85c8c108a0c830442480361802082905de82f8c3daa0ab90b5c832e42d3e2fd512da834c4108a24f50620856ec3f761dbb043d8261c3c8e0be70f03827e42e461fa906418334452c924f58fa88ded45aea09f904c38361c170e1dbb0bdd821ec140e0b7b0b8385e9c5fc92d7585de8c9d43b760d7b05838791c3b4e088517f28320c3c0e0803043d82b9a64eb082905de8281c11ce1fa9040185a542d0617051db08351c10f6177a9bdac20a415f616fb0edd85eec140e094716dac7ea42d2a170492dac300410520bbd0b998a4d418821f5105d882bec2df61efb0edd85eec10f60a070f838239c1a2e0b7b04a382e1c100609f90b418320c2f820a850b64820242baa1e950fd4829cc726b163d050c4a4d617c615bb0edd82bec130e0be705d8827e42e4616d106018237c486a170b101a490d612d6095b05d28c0d613a6177c901ac216c7fab1f5d0ede4bf5618020bbd056c85b6457ab0c41040188f562cf61e7b0b734b7562c4629d50fa28bc543edd29d59f7285c2c16161e1b044d8256c5e2a1f6f15ca823e4130e0b870edd821ec2b760a07062385d1c3df617a705fc8855417621e451dac82e4416c60ad10b898d55611be0bdb06318222c3b560d0490aac20041802082905f1824f42ba21e310b98834c418820adf0fd4829042ea20b810538857d413da1f4d18328253416c615ac95cac316466f217a3063185df411be1f831b4a8222c17b617130fb18be245529369584008292c3b562464954ac2ef416c61f63183282b7c3df20aed0f41831c410062095857d876ec11cd2f1593328dc561802082905f1824f411f2098706c382e1c3b7617bb043d856ec3ef60a070ba382dec2e0e1efb0bd38bf9418821e3105d8831c462ca0cd10b6887ea413da09890bd6856825fcb0c01041482f8c127a1f511db082ec414e21dc10b98834c413da1fa9061685a5415d13ee58600820a4189615ab0eed85c4c3e260b630ad18e9944cca08f904c38361c170e1dbb0bdd821ec2b760a070ba38251c3df631650f18834c418821fa919d48a5962d2a0a8498b2c20a417620d45066882d543f512665862c8f29274cb08010fb78c50411be3065047c8316448cb16051d92828043ca130658600820a42e66098706c3876ec2f7615bb05038311c2e8e0d170b8382fe42c8a1e4505aa857542eaa1e310fd4829cc18821751040488a9613ba0ae89e52c3364614a0c1e9a52c7d7414c524a58f2988292714b177d1452c5c2c12b530a584a9882961a661e251792c58ec11161e6a9392c7e0c2ef93b2584008f4a42c822325840082e0411c23525858585c2c17153925862c82b643ede21258b028781418c61e509b12cdb143b8617c3061185df412b6170b0625856ac2cd63825901287be4604b22e910c24809615723fc5840082ef4430a304504fc831642d7208030b6c827643ede0c1f0fa2858143c0a0c630b1282d043ca136c585de8cf646af21f6f0fa288214430a09f9047c8330c1872304504018300c133a32451ba2c256c4e8b0d5b0b858222c10361ddb051d8332c1ad609db1ca2c5c4c100216851ab0824cc18861ee30b44857d418420a8c9922cd6142efa096b0b858776c147638458b898a116188609329822c3004105208e7057385b9c3b76087b0f3d82bec2ff61e070b3d892126b0b0c030bbe832e42d3e09d305d2486161802082904c382e1c2f0e1dbb043d829ec2b760a070f7d8301c490b0c4105e485f243d8226789042c3004177a0c5919bc85e8c18c608df147c8afe4187216b904018576413b20c41060f856ec7e821dbb057685fec15be0bc90be485c2415e237f90bbe87d8c2e261ddb065c85c2c2d3e096b0ed24dfe612b6170b0b358589257f3080105de8abe410061f830bbe8256c2e160c4b0ad5858143ca20a010b2082a744fe13af984c387be255f30c0105de857643d060c410f7c856ec71f31dbb04c34a3e6180208e70b73876ec3cf617fb0b3d85f242b820c4099bcc78143e263d798ed58222c17b535798bfc8a58474f139798f898a5e612060d3298bcc25ac42f3170b051d4f9e63ea20bb10422822124cf3080910304e9e617c6253904fc823e42d720cb90b4f892e4179217c90b8482bc46ac2096b06b585c2c11160d2b0b35828ec1ab62eb90edd82f9c2e460c030bbe82a7413a60932975cc3004177a15bb04738310410060a4105048300c2eb227a0925cc3004177a17fb0ffd8201c3b7617bb043d856ec140e08e705bd87bec188208030b418ed824a730c0105de82b642db20cd906208307c2b76167b0edd879ec2ff616e70be48200c15e21f8317d0859ac3cd6170b04458256c2c76099d06998794c2ef933d9841482ef43f8222e91aac8b5643e8a1f6f055c878c411f21ef905d885b6419a20b051dac876ec2ff60bc904c487ea42c0e1e070bdd821ec3e8e0ae70f2289d662e8608029dacc20a4140e174711acc7ea416aa0a4496acc78c442b135598f7d821ec100e29598fc482f2262b3170b04b548566177a0c7105d882e444e320ab9047c87be418b21e8311cc87dbc2c0a1dab044582f6c3e26171318a085e8c11be177d057687d8c15bd2399840085b44160a) (ReplayFast.packedGroup 6 0xc01041482ef473a237131dc98f94c1af2167904a0831647e661f7d04e1886cc18e20a711ec1856ec3f761dbb043d8289c3c4e1e070626827043dea0ad116b0486ce10021eed0b768237c15be361306108d2cc3b4a0bb90b4f4b2ce2e161dda9a59c25ac1ad6170b04458776c1ab63f109f99c2004177a37530f7685bb411be0adf1b09820842c423dd30fb785e74608a08030600880cc18820cf5161985f2454670af11919c2824183e3c338b4e895b2586717fb0ffd876ec2f760a0705bd8ed82406715bb05dd876ec2f7617fb0f4387ee467a708490bce82f227ba7314115f1829643cb21ddb05ed87f6c2e16088b0b458226c1536095b0fa58366c13d6177d0ff8827543ec60bad0ad685cf4167a0ccd17a9c57b4143937538414831c414e23d8305c887eec10f61e07069887ea415a20cd1046f8854e57c61f6e9f29c22ac1556170b05458256c2fb617130f898fe4c2efa0ba30bd18237c3ede30538f768814e2da20a709fc9c7d8c15be37938b7689e4e2e620c709dc9c2ef419862c93154987a0c10052d9384008346413aa0aeb0f7585c2c15160b0b0555835e44d27086106b082e0255270bbd16498200c190630929649c5b9c608a1e7b0fc6859ec7b05309385de8200c2d060a8311f14dc4e18021fc10650831c43dda16ed046f82b7c6c261679045582aac2e160a8b04ad85f6c7e21361384008e04c7e22095b0fad85c2c131608ab0f4589f8a4827094105c04e04e10021ddb0bed85c2c15160b0b055589f8e1702094106bc4af8e18c6242d18a048f8e105227630add82eec3f761dbb0bdd821ec2ff616c70f438781c3f722f630fc6831c414e20d310fd485da415a20cd106748237c3ede0aa51bd14bd8e10920bc89bb1c29646149276386008f60c18821eed0fc68237c70c61dbb05038f98c3ede0c631d318cde27cc73b610bbd8f9e410f60d469d31ca8b414b20c1f050485f242f821ffb0bdd82dea70c717fb0f2385f247cf20a090fb78de8e183e0c63052c8cde257470bbd05f18200c3e462da38473876ec17cd25a3860082ef4610626230fbc8330c54122081047385b9c73a21dbb0f3d859ec6e461f450fb782ae418821f5105d8834c4108a2f9c9b91cf60c3dda1f8d046f8f88c17461f130fed85a2c13d60ab904ea8c1141a32098e9f11c2ae44306304504c74988e71062c229d11c5c2c10b52a238b8585a2c12b61fdb1f884b08e64860c5915a18263c458639d11ce18307c2d720ab917ea87dbc66f20c63046f87bb47b063f4112e1c3274614939c385de8336413b21f6f19bc8318c11be16b90f768200c47aa3d829161c3004177a0afb1954876ec193a15bb04738c294183e2f4384ec87b644e8708030adc8310256870d1905ce8275415d616eb0f7585c2c11160a8b0ed5878ec1a662643121a8ca424c8724a504818a80c183d32439040827e473a209870edd856ec7b061eed046f897f4131e0d1910c18275417462b8384f587c4c2d161fda9ec1c300418e20a7106508310453071f51151687dba43070d1905ce8275415d61eeb04f585c2c1516168b04ad878ec3fb624839c2285df271070c011b81820a261070c0104148770c780637038fa287dbc157216b917ea8820413f2098706c3876ec2f7615bb05038251c18821f5105d8834c4108a2db49501c781419b21f6e9101c7b6418813c03865c82ae42d3e37fd04c783464600709d505758fff62e16095b1bb04dff6104624350b858312c2b56166b0bce8ff125bfb0c410ba887ea24bfb179d18124e7f62ebe1f6d17d68263c1a320d9d191e8f3f24dfb170b1d7ec2bac13a92afd863082d84170122fd84aa87ea279fb373d0b118b87410021f6f1e3e823e418b233790bd18318c13aa0aeb0b7587bac13d6170b044582a2c2d16095b0525876ac14361fdb0bbe858142e260a430f28859043e82088c9e3ec300417c6093d04c382e1c3b76087b0add8311c2e8e1efb0bd382fe4697a1e310b988f2b418820a411516829c413da1f4d04ea82bac2dd6170b04458256c14961dab0bbe879442f460d049a5ec791416c638bd8b8987f6c13aa168b04f54fcf63f520d311dac4dcf610020c39065c85a7c13aa0aeb0f7585c2c15160b0b04b587b2c14361da5064482e0416c20ac906608588c2d19323d85de87d143ede1623170e830e4157216b9065c8bf542d3e299d052087d4461ba0afb0b7d87bec3b7617bb043d8239c16f6094705c38200c13f20c03064185a0c150a17c1064a82bc4486a0c1f0b85834ac2cd617590b124c37610520bbd05f1824f417620a710b98834c4108a2f9d0edd8281c3e4e08e70fd485d34100616950b828251c1a8e0b470bdd821ec3cf60d8705d385dec2d4e09f904f68320c2d0617c1047482cb25f3b082905de8261c3c8e09f9044285c1419061695040187ea4733b308105734a6761802082905de82f8c127a310d062085b4419a215bb0fdd859ec3b76087b0f3d82bec3b4e1e070b7387ea410060d310601831c4486a09ed0b8587cb410b60a3b0ade824cc13a6083d0bbe8e0b42f352e1d94f68e8744cca08f89d0ec300410520be3049e8261c170e1dbb043d856ec3ef60a070ba387bec2f4e0c410f1882ec418e231650b688334413da1fa90bd6829242b4129ed841482f8c127a0ad90fa8823e4130e0d8705c3876ec2f76087b050382dec128e1efb0bd382ec414e217310698827b43f5216950542828b42f820af10b048307c4adb095304928bc941a65316d8445858ea42db0bbd0401882544cd9366d8edd82bea4cdb082905de8200c5faa0ce70573878c42f76087b05d887d1c3c0e0cd1058288d625f5b0d491b12832745baa0c390b118ab343ede1f451ae685ae4505a2a2d12568dd14177a177d1e5682ec415f61dbb04738c91410053cad8ae885cc44e5a0ade9256c2ef4180608030473876ec130e0be71e16827e24e5b1f6304fa85c4c3bb60bdb0bed85c2c11160a8b0f0d8226c3b560a1b0ad687c34129a08cd066683412545b0b9104688d55467513c2d85f18300c2e45342d8eed87c4a485b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa915b3c27c4159133679ed3820a4127a1dbd04de832743bba38671d33876ec7ccf0b670aee8226411d217c89d33c30042b761fa70533831043bda1f890b0682c7270cf0c010bfd8301c3b760a7b0add85e1c164e0c410f7c82684149923a793938f69e10b60a5b0b2d85c2c1516168b04ad82cec3c761fdb1b53c2ccc2d3a37610f8985c4c454f0d330499879cc13e61db29253c20043d3a0ac90664857c43e120b809793c251c2f760d869393c30044df61dbd04de8793c193a1ddd0bee8931c19fe1e8d05368269c2b4e17bb043d82eec10ce1e670620877b43f120b1c9613c25bc6ab62427842d85c2c12b63f5b1dc34809e15161eca9fe3c216c2cb6170b0b458256c16761fdb1bb08af6a7b8f1dc51ddd829c419fe1efb1b9d85f7410f609bd05c38216c2cb6170b0b458256c16761fdb15ed8770c57c124c784de877742fba0cff0ffa829b4149a245b0f5349d1e127a0c9913dd85774140e1dbb05b34b51e170e1ef89aa3cb70472752547865382a9c3b7617bb050385bec4f761ec505384991e181217c89d23c33242bd215bc9923c23d43db216090be04b11e180209f90f7c87b643d720c409823c2aa42f220b809fc3c76846d0d2f8786008284417c20c409dc3c296c2cb60a8b0b4582aac3fb628a09ac3c2c0c2ef925878f4e8e61e19ba1dbc94c3c24f41a5a3c5b0aee4fa1e11ba2e878fee876ca6d0f0c010fe4824441a221de106088793c12de0c41068c856ec17761dbb0bdd8321c3c8e0ca70fa38cbec17de25fb137d876c413623aab0b748f01c7eb6095b05ad85c2c15160aeb0be582aa4162a09d506ca82512780f28070b85822ac1af20c390f224a01e10020b0b04ad82cec57b617db054582aac16f20d790b2c8796417020b390bbe497ee10b6165b0b8585a2c12b60b3b0fed8dbee7eb62bda937dc34b42eba2afb8f4e876f265f716d10ae282214190a0c95041c493ee1ada0b6d0bb687db419fe0d7f043f8a9ec3d8a3bba9dbdc2aa42de20ac899bdc3004140e16070f03876ec2f76087b06538269c3f76353b173dc31041262267b8606879b274f71edd0ed94a9ee18020d110ef08304418820bbb0bdd87a1c3e8e1ec50b9887914128a1e550fdc49eee7d7608289dddc20a46d7609310606879b43d4e09a70edd85eec15f6160713408faee3e320c990fd44daee180208291b9d89a043e320c991d5587ea4140e1e070edd821ec194e1fbb04968bcee11ea0c409b9dc300415f616fb0edd85eec2b760aa706208d4ee11ea08d104964e4ee18023f411d108310242770ad904fc4f8ee3b8a096e971dc23743ee5363b85998238c15c62a3b8bbe876cc16b63c3b854587cea58771fc90f0c824641551383b8ee585f2c1056170b05458262c6fb71ddb05ad822ec57b70b330f8985c4c2f4608631aedc5df42ec61db29cedc785414b209d5057587bac2e160a8b04ad82aac7eb61678996dc34cc45b73e5b0bed4f36e1a161f34966dca29415d534db8bee82aa249b7170b044587aac3b561df90b024fd6e3f8623f297adc222c2e35375b842d8316c2e16088b0f0d85c6c1a9a0bcc96adce88c12b5355b8b4e876f24ab7085b15118596a52b70a9505744c56e14b609331f2dc2a2c3c752e5b8fed8d96e2d16165a932dc78ec74b70a8b052d4a96e2bda0c1c992dc59e414420b789e2dc5a5419092c5b8ee2827e268b7164d122dc76ec3c4d385b8fe482ccc195215e50ef282f942fca0cd70b6b835dc2eee09cf0ee78797c12be15df05ef85f7c2c523df311658770c5f961daf04628aa6e6a560c0105de88c6c179217fb0ffd876ec2f7615bb047382dec1882080314c187a0c2d062a330be048c6e1802082905de85c244cd634eb0be482bc47d561dbb057d8791c64660c4105dd87eec2cf617bb043d879ec3e8e1e070b738200c18060c830f418bd8c2d3e1ec51fa087bb42dda08df056f8d2cc3b4a2f4b069c820642b6239730fd487dbc3ed20a849d75c2c2c3d16170b04c58776c3eb63f109a75c300410520bbd0bfd87fec100e1dbb0bdd821ec2b760a07047382dec3df60c4104018a60c3d0616830be08caac10121f6f0fd4857147f41266b8600820a4177a0d6d0bb68237c4b5617fb0ffd8bcac3b7617bb040c856ec140e08e705bd8eaac18821fa90401823d410121e830be0496ae2f923eab0edd82bec3d8a39d09f55c3004105215bb05038adca75570c011640820a265570c0105de856ec11ce0c410401833d4141215c1060f8e98c5be52f2b860085fec100e1dbb043d856ec3df60c4114c185ec26a571e310f62898ac1b1a1f891095c2f242b4217fb0edd87dea4c570c0105de8930418e21dbb0f7d8239c10f6080304038349c2d060bc90f50821325f970c0104148771465522a09047382b9c608a1dbb043d85e042ff624c10f0388da417921eed0f188262411be0bb11e6587ea2459734cb12a54f32e17220cd110a94d32e52b217fb0edd87dec3c621f890b06856825e970d390bbe8e5cc3d8a095b0fb785c2c62ca1ddb05b185c4a4a970c0105de87b14604a30450f7c8200c3b5e0c0304628a22c18820a411d10833d41ada1eed0b768237c15be1e231a598a62c2d3e33d30403821ec3df6398b0fb78318c66f20c591d314e62e2fb22c3294c5c200465161da5121a85c2c171608ab06bc8308419c1328b8400834e41272177d05c087d6c7117098b0f454a22e100208290add87eec7e821dbb043d835b43dda16ed0bfd8781c11be0adf05e485f242e120af119e985a7c3c4634b30ed2834e41272177d04ad87d6c1712170b04c587ea42cd61e8b060482e04183e09590b1249fce18123763060f4afce18120a09124048fce1446177c9ef9c30e46be52df38b4e8c2926be71ec512d1876bc118a1e231579487ce10520bc90be48362410121fa89d79c5fec17912af396c98263c5ce60afb0f7d876ec10f615bb05038201c2f3a0c01041482f242f9216a115b9c31041012237385c487ea27ae70d791209859e26ae70ba518bc824ca72e70c6318a08cde43bb61e591c524b9ce1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d9e95dfc768c56be1f1291dfc357c2e7e093f1838858fa4b7f1e19048c834646802170b05c58206c11c2088c935fc2ccc3bb630bf0b8582b7416761db2965fcb0ec2b7934bf8f71876cc13b628bf844585cea617f1ddb0fed85c2c2d161dcb0b2d8b0ec3b792b3f8b6e890da667f0add0fd1876f45cb609129a9fc5cc4177d253f85ee8202c3c860bac989fc7b54587623df0b894b8fe1ada176d0fd8831c42da20cdf13dd488fe2e160aca9e1fc20043f920a91041b82e5c3eba0d1919af876f27fbf1fc905998579417ca17e50b148c20c4c4523df96598772a7bbf3a230ade4b77e2b7a1dbd0bee8f27a73bf0cd10fd44a77e3de60a7298efc300415f61efb0edd821ec2b760b871ecf4ab7e177a2fd50401827e459bf38f904734d37e10b61ddb04de832b4162530df859982c4c19c61f630ed98f27c2efa2b5f8b0187dca66bf085b062d85c2c1116095b0b8d85df417460bcc98afc300415f20ad90620856ec17761dbb0bdd82bec3e8e0bb1162fc2c141489345f84fc87be42d722fd4942fcdd8412b6170b042d8d56a5f3f0bcd17ad8316a4f3f0d11051f4ee7e6ec20b9d19cfc256c74461dbc9ecfc84ec18812d9f8620857641005259f8688827da733f27bb05d84a67e1a221e110fc74867e2dca1f650f474ba7e1666085b0b2d85c2c2d160b3b0fed898ba793f1fc9059982b742dba39369c4fc2aa42f960a8b05ad8dd827e3f1fc90b6e82b3415520be90f564ac7e2f860c230bbe8256c1ab60b5b0b858222c1516085b0eed8326c3e762a1f067185f8c7ddd2a1f859982c4c3f461db305ee826f4159a15bd058687ab2603f0c850aea825127fdf0d730ed94bfbe10fe1eed11a749fbe166609bd0bee832b4179a0b1b0f8d85c2c2d161dcb059d85aec4f9e1db29f77c2ccc1846177d04ad82d6c2e160a8b058d87cec3b660add0ede85c34137a0cad0ae6483be3f920b330ee582cec3b660add04de85f74195a0aa90ae6879a43e361f730b4585aea62df0cb90f2a87be4659e16449b37c20043f920bdd0ade826f4175a0b0d0b6e8210c15520a550ff485c8417e9206f8fd082e027f5f0b330fb18338c2fc6177d0ed98780c15ba17cc9ed7c200416660b8b04a582c6c2d6216e10b108f2bc137a0add0b66876cc135a173b04458326a795f1fc9059985f74195a0aa90be5820ac1516098b05ad822ec2efa1db30f0182b742b99232f8fe482ccc545e0bdd0bee82aa43b96082b0b858262c3bb608bb1317c2c4c3f461db29517c26f4139a16cd0589876b4471e1dda9217c2cec3e76170b05458252c191630570b584df3e2e2a1e0493e7c7f241552374f0f8a8973c3b793dcf866e82aa25b9f1da31ae7c354c3ee525cf8bf1830cc3ee529cf840087f243ba217d118234bb3e16660ce30b56876cc3dba09bc9967ce3e42e8d22cf859985c4c3e261f630671888da719f0829044c85da42f9120cf8fe4876f45e9f166905644dd3e3f920b330ee582cec74f60aa891a7cfe1c5c6e0b911dc7858d4749e1e4f068c85b4477760bef067f8ff1c6c1d3a4f8b72825bc3c46244f1c4b4f13e17c61e2705f38da5a489f2c3b0ee585f2c105616d10b8582a2c131637db05f74ee3e6a1e1e4f0bce8b63a471f170b044d4f63e46e60bc896c7c2a6411a20ad11347876ec2ff60bc91b4782e247555368f8f62893024d1f0c010414856ec140e0c410fd4858c413120bc90403821ec3df61ec506384fc3e14721da49787c2c2c19161e8b0b8582a2c13161ddb0f9d87d6c57b5350f868c8903c601e3fc710874c43e2e162c0e9087c9eec66f60cff1b07c7a74766d260f9ddd833fa741f094b05a585c2c2d16165b1607c7a744b0e200e9207cb5dc7aee3ff71807c5b4417dd200f90fb876f27fef1fc905688f1dc5dee096f12fd8fd6c4b0e095b05ad85c2c15160acb0be58929c155121f7846e8fbde486e15bc977bcebdc12de0ad11e3b4ebde166628070b85822ac15d61ddb05bc835e43e26171305818590c10c60c050bbe8275416b617f31a4b4cdde3c4e39e106204f5de3d3a2f9696bbc5b4415a20bef1e3b825bc7c6e0b0b064587a2c2e160a8b04c58776c3e761f5b1b7d4f1de3b8a3bbb1ddb833fa48ef0c010f138349c3b76087b0add8281c3df63bc106204eede18021fc9041487a74766e085b062d8596c2e16088b0b458772c12b60b3b051587f6c57b61dc3179b82aa42dd21fa91d558281c3b760afb04c3831c419421ef8979bc3374162a273784f882da2766f1fc905998961c3b7a15bd046e8d4de2fba0bdd1c9bc2aa43b66082b04c5822ea7c6f269304004b8de5c2e38171f4b87b14586d2a3785548c8de64020b5a911bc5df43b461db2961bcb35c77ae1e4e921bc7f2416661dcb059d880de5d0e0aa89febc20042f421e6105c049f5e77520c409debc300411620a99053885bec6e7617bb0fe085e04128e0aa70bb3834b4530e175d05f78df9c4bf60a5b0f7082a2c3f152cd7840087f24127a1e9d17cb8d15c10b6170b0ee58a95c14e216fb1b9d85eec3f820947055385d9c17020d2d14c3835842eba15dd05f7825bc10d23dc705544a95e4e8e27bb06968281c3b760ca69a2bc9bec652e385786538b3a44f75305784008598417420b8097cbc7f2416660b0b064585c2c1516085b0be587cec4b0e1dbd0ade8a65e7d0e0aa898cbc5c6411321fa89f4bc58d43c6a26969b4bc7c8c2c9926979c4b8793c7b4e3297937d82a9c2f7616fb05384d25e15161f3b0ed94e25e166616e50572825bc113e169d0f118254c1a660a3b0f1d85c2c15160b3b052d85f6c3b7a15bd0b898845e11ba3e1785f9876ca5c2f2c3b0ee585f2c1056170b05458262c3bb60a3b05ad822ec6d4d381792a3824b41a5a08f50bae88e9c57cd37e7937d876f453ce1e4e95f3c939c3c9e2de70b728b09a5bcf2ee71a738fb9c3b7a29e7864e88b9c3b762ae69f73c909c7c752ee78bc688b9c3b763da71573c26f43bba3a669173c20a4127a17fb1f334d39e66ce2c269273c7f244df61e9d042d8296c2e160a8b0ee587b2c76cf) (ReplayFast.packedGroup 6 0xae1056459e46102215e106205ee463de21624adc8c300418221de106205ce46fb221e5f059f9a044bdc17d918fe482ccca3220c5d0f2e834bc7742459192ad8316cf142088b0f0185c6c2b99519185999b2443f2e09cf0f3e9508410b60a5b2eb085c2c15161f330ee5825ac10761e3b2e0882e7418a67c918ae9878cab92316510be65b2463f920b332f88857943bca0cd72c485e24614361f0cac48c2754bfc209eb0b8585a2c12b61fdb1bb087c4abe2308010fe482cccdc224e612a108216c18b60a5b3c508956cbac2170b044582a2c3c061603051187ccc15ba0b0b0ee58292c2e361ecb33908ba7c155217cd0b8a9d5042ca2164112535b84610021fc90f8882a44a4225ee0a308c2ccc11360b3b0ed98338c17ba1daca908de284bac217bd056e8cd7ab82308010fe482664173209cf069782aa42f2a08890ed25a04618b65d61044582b742e365e20a008dd8847eb62b82aff0c2bac10b676211dd095082afc30b33064982a4c136615b30f9b8243cc5c173e186ce87d74bdc217b53ef0c316cc3c20c1cb6f0c3004177a16c504fc87be42d720ab916cf567863d3a09f112c38587418b661e184458366a83c33e3712535fb86140e1fa8af70c7d7455f56ee18bca93b86111217a4bb70c5eec14f615c705639ab82f5c308c704e39ab863f8a1664a570c30042c2217e1062058b863f920b9d0f19828ec3c76170b05458772c14b615bd0ede963862fba16dd0554523863eba5a60b870c5b941ade1e230f8988b6c2c655f618add87eec3b76087b0bfd8781c67a67b6198cb820a2b6c30b3304ad82d6c2e160a8b0eed87cecb2417d619cbf82ccabac3796105995b58611360b3b22e087ab2aac3165904ac822528ac31e1504ea5e58610b6165b0b8585a2c16761fdb2c9058586138e0d64a0b0c5b6410057e618f08835babcc309390b1c859529cc356613c5095082acc30c2312ad950828cc330253d30caf8468bd5a61840082ccc97420d810fcb826dc139e0d2f065782404a842085b062d8596c2e16088b0b4582a6c16761f4b06cd82aec3fb60b130671876cc18a6169d0fb987c541a2a1ff10af685872d74320ff06b252e86fb427120b9d0c5b943c4617aeb1d0c2e5c2dca1656bed0c2ccce3420c93054991682eb431dd90504972842f9145a19aad8296c15161e3b0b4e878cae343082320d09e2846ab541a18400832d413ae08f70f2f82cfcbc420b1b0b8d85c2c11160c5b05ed826f43b7a0b1305ee830ccf3015ca184038b0cc9943087b0f7d5d2862d6e0b110bdb592862e4e1e7b0fc35e28610b6165b0b8585a2c12b61fdb34905828616661ddb05ed85c2c11160b3b055d87dcc3b656721b990857342e36088b062d8ee848381732185998793469be61c10b858316c2cb60b3b044585a2c15761fdb0fb9964868b820b12b490c5df43ec60b12b890c7c4c3fb6168b0b2d8d56afc43090f13905788610020cb50b5a85732ec431fc90599857943bca09d4bd10c345c14e55a2185a98345412494a21840087f243e220a9105e650886177a08e704f38200c141a15c2ba10c2094194954218b4e9ef02c843782106c3510862d8a7ac0bc10c5eec3d8d582186ba82d64110548218ee595f04c041502198228a822c0430b330ee5820ac2e16098b0eed822eccb8157c18b8587e8c685947c186a985df2f78315bd05ee8b77ad7830b3321e0876cc7e2263c1965982cea87830b3304ad82d6c2e160a8b0eed87ceccb83171322e0c338c3b6579c1840082de42cf20a2138e0c5d84170151c19f1b82de2c3832b1f20e0d350419c60b331bb082d6c15161f3b0ed982b7450bd7ac1865c87be2b58308290b998285462de1e9ea960c3004177a0ab90b5c831041006175104738d9b4176164c18ae3835928983090b05395e3061a220c2eac60c76ec3f4e0a671b7f5c3063c620c40a860c7bec9802087b0b5c8b51abe8327bb066882ec29e830c010414833443f520a070b038781c3b7617bb043d8261c3e8e1fbb062082ae458be0af8a6a0d46046ec17541840087f2416660ce30fb185f8cf082085b062d8596c2e16088b0b4582c2c3b96162b04ad82cec2e360abb05a587f6c2efa1db31fd782b743f2229cf06288aefc170216b105548f2bc3eaa0c210ff45e10616664b810bbe8780c2c0679810b858252c16361ddb380082b742dba3c9f0ed985f441562242f0fc88f6ba9703095b06ad82d6c2e16088b0545878ac3fd60c9b0be587cece60233ff17ff5e60616660b3b1077876cc15ba27eea8c0c256c1ab60b5b0b858222c15161ddb0f1587fac193617cb0f9d82c4c10020b330fd1876cc17ba366f04de8fc7c10865500a640c7d4418817481b0808c14aa903085b3380876f289033d771f1b8909ab1030c0105de8f9042c9a0a4d0401823d43c1a0c40af80c76ec14cd6f018f3185b6413f22f270f8259c0616660adb0eed82c4c14065900a580c2834100573018fe485f445d9e0aa8a180c2ef410062adf2e008239a9a031dad0f56954061a420bf4b280c308c2f86177cbc80c5eec154d590186b98298ad2030bdd0ade876f42fba374eb080c7bec980231df043d856e45a8d4e0185de8281c3c0e307f0edd821ec130e0ae704fc87be42db22608b100c5b44733d420185038c1fcb8031dbb055c8ebe298030bbd057d87bec3b76087b047382e1c4dfe0802a400c5d5414e570019a6f82c4c2b9a1f630f0185df25fff0b3304de82b743b660ce31b374cffe12960b1b042d82ac418a2232f0fb185f8c795d31ff8ade82f742fba38fe977fc996c2b7936ff8ef682c724dff16d904fc4ebfe16661e1b044d82cec129a1db30671876b249ff297905314e3fe3bb630bf0b858dd3a41ff1dbb04e34fdfe3b9617cb041585c2c1516098b0eed82d6c1176376111674d5fe6ec20d3292bfc23743b79397f85ee876ca52ff0ae3062a85e1242ff08290b688334412fe0cdf0fd44e9fe11fe16df0b3f82efc78ff27bb18294b1fe3dda0a709a3fc76fc3f7e1f5f143fc9eec60e1307f86008281c3c0e1dbb043d8261c3f76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16430bbe506a611561ddb2f54c35e42c861712a754cb0ec627e1dcb0b219f7228d5372890ed95eaa610021ddb0bed85c2c15160b0b0ee582aac143623213ce0835e41a860b392a948d90289530c5b27f88596ab153088b0b6d8298a91530ae73844821ec3c0e7b60a054c7f2416660d730bb987c4c3fb638ff0b45827ac2cb6788904ea5aca6bb121fc8a594c76cc17e616bca994c5cb4f20216faa194c30a4122a0bc530045b4a62d1a0a8d0f90954a615820b80b294de8241001452985818298af2531fc90599876cc486e0bf30ff9835a471794129859d9f8a63f920b330ede856f490521db322148dd3a8c530adb0eed828ec49fe1f12a514c2ccc2ebe2321189f8772c1056170b04c58776c147608bb115387c4a885317e904b994624d0533e5b0699520a616660bf30af985c4c45b60932bfe4c7f8417615fc985f18334c11461782bbe4c28ec1a6557c99e19829dacf933987055451f2615da16d1043856f263fc22fe4b5e4c206c1436170b05458dd3c14b61dbcbee4c5c2c11560d78b6e4c5c2c16163fd6bae4c2c0c3b460b79374485c2c115559c9840082ccc1ae66ec90f4c832bc16f21db33944822aadd930b333964835e4115616ab0b8585a2c1676093b3fc4876cae59308010fe482ccc2c86098531a482de411560cab0b858222c3b96172b0f558786c11361edb059d876ac2db61ee30ed987ef4d69227210bca85fa43bd208b90f9095122d6931fc90b6e825a4c5120a62b1a4c7f2416660b0338248324c15265a4930a48f73c10021dcb0be585c2c15160adb064591922c29308010bca822e42e561f2b0b858222c15b61f0b2324c2e042cb234a4ad24c20043f921f210490911242fd26ff10b858786c11361edb0f7195126135a0acd04a6511263f925e6104758222c17963dceb824ca8ec16655049854582d6ac0930cc92228856f2ff130c930549858cadf1317c905389de2699420806abc4c30047e820c71057d87bec3b76087b05038201cc7130bc910f99f6262f120c40aec4c5fa410796d8984008776c2fb6170b05458256c1556177d0f4c82de293130939054487e92a3130b330f7585f6c13aa0b730f895ba261666095b059d876ccec4240110f7582c0c15160aab05bc5ca262e160b3aa944c2444187d628985bc8581415561df9054587a142fb61712aa44c7f1412c96489852c878543c4978898bf4856f2b11361e10f0e5a226180a0a62a444c5e542f4970898600820a411ce0ae70b73876ec10f61e7b0bfd8781c2cf617c905e482e243f127d090fd45cc26730e2720a984c300457e60828a184c7dd410057d09840483102ba131dcb05e585c2c1116085b0bcd820f42b797909841482bec3df61dbb043d8281c100e26470fd45f8262fe20d24af04c58e417016e098f71827542c725ff0ab04c5c2c16156609858a827528c137de10ede5e82614c271c0ad04c2004158208d8a504c7894124a08c10bac58826105217c90bfd87fec3b7617bb050385c1c3f520cd105745e02610020d7904a0859e29013080105c08236487e1600985d285e9412721688aff8d558417016ff1851d858ca9fe3088b0b4585b6c3fb60a630f895efc6173a2eff0f195afc617f21644a5f8c2c84170173f1844585b2aa7e30a49062058fc62b420c40a1f8cc96c10017df1b928858643c320919068c82c6419aa16d53e7887c4c3bb6170b0ee5907c43e6e7e20a0f8c2004ede20a810b4082cdcc36176f1bd78826dc139e0d2f161d5ebc6100262f1047b8797c1a0208811a0058bc6d36215df30d85f3c63f920b330ee191dc4195209e505f285f9419ae16d706bb85ddc139e1dcf0f2f8257c3dbe15df05ef85f7c15661eb323688263a8ee3080105999e9c43d320d990fcb826dc1a5e0caf04808b0ec3b96082b0b858262c189615ab058d8216c3bb60cbb045d87814162616510671876cc793e1f7305e685f34195a0bed0b5e5e9c61002447104eb823dc167e16bf0680822046802170b058d8776cbc420b1306718f27a88e36871059b87cdcc361687185999a6c419260a930f49832dc121e0b0f0b5787f7c137e0bff04a789c84e1c21dcb05e585c2c11160a3b06b587b143c460d6f0f08996c4604a0c9d0f19596c63df24421061c966c6174a0a5eb4d8d86c42c1e1eff31a8546c62e161dcab0d8d3ac4116e0d0f0bef877fcc6a14eb1840087f24166650d106548279417ca17e5066b85b5c1aee17770ee78257c3dbe0ab30f598263c8da21f131a598ebac3bb60bdb0bed85c2c11160a8b04ad8292c3b561e6b0b8d8236c15560a1b0f1d964c42dca08e50572876bc2d3e0c1f3c189f4c6ea62095905bc879042c497531840082e045316093906ac859e2b26308013e18834341222179d3a188e16c5f961f830ed785df472e616530699858ccb04208bd05c085944c1a217cd051087c0c2cf17c318baf9e0c43b5e1e1128e85d0c6c3a27bd10baf9c744f06308013ce09bf4417020a610afa835e46c820b390fda85df2dfa308010bb0821d42e82168d045e85f32f7a3080106868e16ccba21f830ed785df472e61f5d0f3a85f342ca217410b2082de2cba31dc519548c09467d22c5b05208e492e3a31daf28e8c771473f961d18400876841222175f04ce82a342d1a15f5043a82e028da31dc3256885b943c461daea568cdd8412b6170b0625856ac2cd61ec522688343412461daf0f088e7f289a3175f04888788c3b5e179d1c125c3463b767ae0a868c5a748ea160d185bc835e41286177d0f2c87c0cb92177518fc483102aea3095b0b85832ea8ea349510fe482ccc18ba0a5d0f2e916442d7963518fe482aa43b9617cb0415920842e160a8b04c58776c19760b5b045d8c37a92a31f5d272887c4c4ab616bd05ee9af0418a660a0a728cdd8412b65b610b85832ecef217a5186cd85872b4a31fe104f08310294a317b5050e5c94610021fc9247095f84f0a21e7104b887d743d3a54518464991463b7a44519d2d87b2af0a31fc939c8828a42c521e290b6e9508418b65d61044587c5415767791862987dcaaf23) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166cae82c5c2c1116086b0f3599f62aa0b08010f4e8337413e27e692a28828741a820c21057058416177a17fd0ffe85cdc3c1e5618a702c332c3d11760586a687732ac0b1fc90599948142b7a1dbd39b487fcc1ad23002a902c2ccc10b60a5b0b2d85c2c1516168b04ad878ec3fb637610499827cc2e2568058b769ec62900b1e270b93876ec3cf615bb047387e1cf3f16ff985708833a9ff3085b052d85c2c151608cb0fc587b2c3d120ae106645cfe693d21db2a9fcc216c2cb6170b0b4585fac3c36089b0fed97f6416260c6304a65e7e618020bbd0ee28b16ce3f31ef904dc87ae45b3d41f98f6282912fdf30b330ed982cec3e76170b05458776c16b63f5b20d487c4ceb927048b97cd12044b0d52f98b2487ea2c5f30829050387c1c14321fa8b67cc20a4140e09c70fd4825541ac944f9864985a4c92b158f984009ff642d321e9904cc8366417321db70ae7832bc155e1f01063e879f4a6f21f61053c82aac15160a5b12c354de6169e5b390f4e8e3fc166643b937dc8216c18b61e5b36ac85c2c1116098b0ed087dac15361edb059d8dd3c3b560abb0af5857b43b664a190f8a87d3c13aa09c5313c87c4c3ce659e0b13cc770c2fc61f73201c87e4c14a616e306678595419ca0cd90b52827e4130e0d870edd85eec118e1ec7041291262df731fc90ede856f48fb209691ba785cec2e16088b04a585e6c156216ad041e50ee63f92171305898770ca3721dbd04b4835a43dba16dd1ba795ea42e1615ab0b02546e61666085b062d8296c3cb66d590b858222c1516098b0ed0820ec16761dab0f3587b2c3c7615eb0ed9928643e2a1e730fa7827543c4a1e3304e28333c2ba609a5067283364192a16a50464827e415e2098706c3876ec2f7608c70f6382094e2d15b39859987ccc3d3a1fc905999c8e4fc721dbd0ade825a43fe60bf305ee8275415d609eb0b8585a2c2c960bab05a582e1414620ab0bf1cc316c2cb61e5b044585a2c13160a2b0ed585b6c3fb615eb250c9e0e2e4731fc90faa835a414d21dbd2a288216c2e1608cb04b587a243da60ba4bc1cc2ccc13aa17f305898298c18a216dd139b500e62d0a1ee2bfecdbf644b0d5fd9a68082002dfb3085b29ec85c2c16163056b3ecc5f14124947d98599876f42b7a1edd1f0b52f6616660bf3041e54f6610021fc9042d8296c2cb6170b054585a2c16161ecb05a587ac481b21791063482e043c421748b0ecd9d643f921dbd1067825a43d961eb105458352acdb31ef30ed951b663f920b3305648833c2cd20a6905b697162c5b30801066482b243c424168b66cc2ccc17ba16ad0ed982dcc162544d9a06c83324404e0d4ab46cc244491b3299f06475c366d7321e233bac5836619ba1ebca06cc23b42d617f5984f887a7415916f598fe487cf45e9d7759b8ac90162aeb30cb905cf59d6610b6165b0b8585a2c16160b4b29ac5cd661ae62436a9acc7f242d621eb12074825a4c8a16d598fe48296c2cb60a8b0b4587b2c16961eb1063482b2292b30cdd2cf05c566c2b21623063f58566fcb216230beb5f9669f3216230baf830fc2f7e1ef705ce8dd84f4b3095b05ad87d6c2e160a8b04c582b2c2f961e8b3f3457166f7321ebcb62cd940412b60b5b208c85c2c1516085b0be587cec3b7a70598fe482ccc4b0e2996a02cd7e642c46086eafccc588c533d6f998f088263a9f33162304175de66167e17bf1dd08b56cca017b9984ea87fcc10796b998f0c824641a326299274c97664fb337e6104a7576663f9279990ed7859bc2cae17b7151b9ca62f333499938cc878442d6d49998f0882e5ae333569905ad82a2c2f961e1104c78293c58754e9985a7878443e1d569984009ca64533e65010680822047b420b8eb94cc21bc2f5e6500b14cc288c3f860923063f85f5c105e1ef73fd455266cf220c00b24cc5cc48f914499864a833641149589986648833c2bd20aa8b84cc24ccde320cc8b04cc254c3be20d3305649bc661a76098b0ae55dc66b4a20c00ab8cc223c12220c2ea38cc33b4f6331ff5052656c662e621fb0b58cc2f242f920b890fc494c22c6330d170b8b87c5c3b76087b0f3d85fec3f760d07228cc300410520bc90be482824181227d6a88cca67c1222086ea08cc256c16b6170b05458216c2f962cbeab0cd56a41afd6619840087a641b32090110925a86610c61f72a50cc2c5410a21604a90cc20043f921e8104c0879c412e2177d0464888fc12b564198b038241c2f760a7b0fa38591cd7e17019862385d1cd7e160198bfd8301c3b760a7b0add85e1c588d77e984318df3aafd36be90638829c41a621e311d555afa615f61efb0edd821ec2b7608e705c39b782bbd34e013080937a64f762680baf4c256c16b6170b05458216ca90269e98f9d939a293d30b330f8985c4c1ae61da30f39876f42efa0a5b062182a2c91d166e98eed87f6c617e170b0b4585b74a4d172e9859987ccc3f4626bf0f895f3a61666095b059d939a457b61db3052d912a413e60a8b0481923a63c760a32b874c30742c3a0cc10bba503a610021fc90bc8831a417021e210fa455da63f920b3305f982fa410795b6986818240c18394b69859d9e4a2e6d341290b858776c14761f130b89834cc126609030621971a2cad31ecb3f34515a615961ecb2cb4c5c2cd2d30a8b052d8b03ae2d30cd90f92545a616661f332054505a616820b80bf34c7f24494e3b66b734c27c415514e698599876f4422e15bcb334c776c3fb630bf0b8585a2c11ba0cdd2934c596c7ded626984ec826e410057c6984b0881bab8d30b330bbe9c12412b60bf31eef591a6181a093111605e1a617461fa31aed5a1a616620c70a434c256c2e16094aa834c2aa42ee617e904ea5fea6187e2321191b85df29f531743066183512af530b330ed98298c1676170b056d5aea65e4a0b24a5d4c28f43f5173a98f9882862a7531e63040158ea615061f22a1d4c5ccc1a2e0a9722605b6a617a60d64a6d4c7fd4eb530ced0426556a6177a1733055185a8c3d4609a3047e82ecc5fdd51a98edd9e882c353) (ReplayFast.packedGroup 6 0x70250603829ec2f0e4420a31ac7b44648d7a3584c3876ec188e1747391ac2fe4148952359c7c9c062c46b1fc9053482252f86b0b3337ea87ccc93d240a9185f550d6166649e93e74876cc17461763284a520d610b6165b0b8585a2c3fb617133e7487c4adfab0b3339b48ff1c8c525205235451f56b1321fc8bdeac5eec3d8e0aa4b5eac5a74a0a94bd586b287924188153d58b0483102c7ab17fb0ffd876ec2f7608c70f639d082ebab0bbd0b9982e4cd3aa16febcead9264d0aa0944b4eac21243fea171d05338599c3b7617bb0bfd82eec5f0e6b18bb6ac3004f5aa0bbcb36ac79243b720d64bd6ac26d42b6a0aef0f1f9cb562b8a09113e2258b563f1215a0a16ac5d8c2da6080aae6ac338c2e256cd5860089204105174d586008281c3c0e1dbb043d82bec3f760c71386ac24c4188150d585ce85e5ac1ab1f8304015035615d20af306b157d561802093d0add87dec14ce1f67062087e243e3a15a10498878f2e6ab0c010add8299c18821f890b8e5755610127750b6aac31ccc2094d5585bc835e41ab2095919455155610520afb0b7d876ec2f760a0704a38a5943f5141558b98821c2fcab15c5066885c12dcab0bbd0fd38299c11ce1ded258085c72f4ab17bb0ae3569562f7664c0b52ac2ef42e6608e7068b8200c3ba60a72be2ac791c128e1dbb0bdd8281c2df65704b22ac254416d14455853185df4514a0adab42acafa415f548558f4e87c3ae0ab0c2921b254156100257950f4c82664139e0d2f0f3c9de56a92a7d94abcac2ccc972a7395055987accd3296b9584aa82862972b24271dd05ce56be2a5294a9cac200c2cc616f2a1cac7f541ac97d958599822ac1556170b05458296c2fb61dbd0ade9cd643e256995bb1082bac3dd609eb0b8582a2c2d16095b374482aac3fb65ea90bbe59a56152a0c99056882ba42e5a0af1394ac2ed43c3952959213876f42b7a0b3328b49fbe4f62a2436ba4ad1aa410b55495845582aac2e160a8b059d8296c2fb647d90b8954256b8d2177d0b898b2cc12b55f1585998909c3b7a15bd0f6e92da4fdf27b158b8582fcc49616b158599825f41afa0893064982a4c2d261e9304d9856cc196e090f058785abc3fbe09bf05ff87ffc14fa08b30b5997594f42a76150b1985a748dc976158fe4830a42d3a4be50b195e8563b42169d0fe49af9418527c152a729eb14129d7c158fe4858ccf58a0a3b0f1d8253c2e160a8b0585825ac14b665290ade831fc3bba17dd0af482a6415fe48890ffa8297c11ca084919e9963042ff56be5b17287f2297cb08010fe4828ec2c761e3b049d85c2c11160a8b0b4582c2c3db6176b0f758296c2fb616ab0ade85c4c16f20d790bf485f74dc116ee585558286cedcb0b7906bc9b4a4100146e58fe4828ec3c76170b05458772cceca0aa8b172c58cc14761e3b0b8582a2c3b960a5b33e45539614660a3b0b8582c2cca52179d063f5239610021ecb055582b2419920b7906bc8230497e14f658fe482b2c10b63a46b3b2c7f243dd60a5b0bed876f42e261f1306b49672413a94365ac7c9ae12facb1ddd050c575961ade5bc504a785b94fb32169d3cb251596e1122a08bcb2dda94d74a7265069a9ed84140e1e072700876ec10f617ef04c387eec15ce09f90f7c83164c4ca0c9f0f0a88292e4cb7c65051954996d7d23070b132c30045e860bbcbe32c7f2414761e3b049d85c2c1516168b05858772c2fd60a5b0bed8586c3b7a15bd0f8985d742b463dcf0b7485f74984a0aff0ee293894bd495ba58b768d51ad74b0a992a1285ba414660a3b0f1d824ec2e160a8b0b4585fac14b617db0b0d876f42b7a1f130bae85f742b460aff0ee290294bd4b0c7f0b7685e746a8d76a5aa1285ba4b64a0a99359285c2c2fd61dc50519878ec12760a8b0b458296c2fb6161b0ede856f43e26175d0bee8568c15fe40a5063f8a8242f3a7088a052c2a342d1a17f505da87b343f820b7f1d5591c9660e20aed299456c963b8a4b24b592c28ec14654b258519828ec3c76093b0b8582a2c2d160b0b0bf58296c2fb6161b0ede856f43e26175d0bee8568c15fe4c252712831fc5412179d245453896100250250f8682ed43d9a0d41054c82dfc464a0aed183887f042df63aab0bdd82a9c2e594c258400858842fe954258519828ec3c76170b05458772c14b67308b812d8e2418015025be3482002c04b0bbd25a293f1458b66fc5b13487be29f8b098705c3876ec10f60a070f7d8a1fab78b49593d625af163f9265c505548772c2f96170b05458252c15960c8b0f5898b6481b165c58fe4987142b7a60490b2d87ba42d160b4b206c587163f9215e905f491362bd8b085b052d85c2c15160b0b0ee5995a28d8b2afd04005eb1610021fc905ce858ccf7e20a3b0f1d834ec2e160a8b04c582c2c3b961eab05d587b6c3dd617db0ae589c842e261f130bf485f742bd20be90f7182754199208c90f2082e0414420d850402857e2968b08e7057394d163b76087b057d8781c50fd5d458f769d512da8b0c8305425351613e60932baa2c30043b8a0d1115048239c15ce16e70edd821ec3cf60afb0f03859ec4f766e4585388ef04f0897645857d8dcec3b761f270ba65e916180215c50538831c43ea21631062058916e60a0828a122c365413a97c458f76821343c4e0d270edd821ec140e1efb1e3f5e11611a20c40ac22d8a1410516845840087a64173209010f8082d3c19ca0ccf0f78824542c4a1e6b044585e2c2d960c5b37fc5ae16166644f936c25ce1618020bbd162d87be42db20ad913a15b616e10a4a8538c25d616d00a55858f1385c9c3b761e7b0add8239c3f0e6de0b8c2c961c7aee085b062d8296c2e16088b05458772c15360d9b0fc587b2c2bda5504b542c2344a7e14a858400824043e026484b142c789c1a4e1dbb043d8281c3df61fa913dd9a1a2c90b2587052d82a2c3f161ecb05709fd62e10b0801397c87a6413322587052d82a2c155677058f11859e2ae0b27bb23e459c1610520a070f5387ea4147a0b3104b65cc16140e1ea70fd482cc4147a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x489d856c96f22e13b1fc90b6e831a41799409d8b7482aa2fe3b1e072700821ec15ce2a08bb8ec5fb43e19571db2949cc72ce3b09870fdd82b9c54126de0b58ec2f143b494b1d8f6290552e63b1f6d298ec248cd7a9631d8eed85f6c3fb6170b054585a2c3b961ecb0b2d914768faa15bcbc8ed1b148fa9591daea283394923b1ef93132827e2a23b15bb29a287eea823b085b2f6285c2c16163e36a70ec349c99423070ab0ec776c2fb6170b054582c2c3b961ecb390ecf8dcfcd1521d86898776cd19a17dabe0ec3004bec243ed19e9530762c820b50ba0ec20043f9216810f88822442efa4869055852076167e3ba116ad85df2c03b17c506925007616661f330ff989bf4486d4fed844593812efdb0b330bbe8256c16b6170b05458216c3e761dbd0f6e958143b6543ed84248301c14f617870f7c827e43d7209b9373a83102f3db61d935e2567b62c460c3eb4f6c2d3c1a224f98b8f6c31fc1a220d6eb0f6c3674d8b141ed8600820a42e660be3049e984049a6a442113dd8261c1b0e0b870edd85eec10f615bb04638271cf5c20947041387a5c3f8a0a653e5a82ec411420d31062087ea415b21695054287cd4181608f3068553db694120800bbb6c7f2415ba16dd23b6dc124f6db1fdd055456db63f920b330654857943bca0be50bf28335c2dae0d7704e78797c17be1629059482acc3d660c1f38169b9b42c461e230baf876bc1a227e74b736dd0b4c45a08792a668263ca65a594d054c949b42ebe09113dd6549b6133a454d2fd6994a4ddca0a8b0bed85c4c80da170b04ad85df418860a43049982a341276168b0b0d501b61156081b3b7257eb616161e8b0b858262c3bb60a3b0fad8920af75b0d0d2ad69d6b4193a385b04248cf4c2fa617fb0edd8231c138e5488bad6d1534cb5955ad861c8abcacb5b1e553356856ec8d1a1dbb056982bec12660a3b0f1d85c2c1516095b0bed85df47f261712b356c20041802082928a6876ec140e08c704e39eb843f8a0ad30532824cc1b121789051d878ec12761fa9062085c2c1516168b0ba8829041616095b0bed85aac1702177d0f8985c4c87e215a305b18fe4c18b24555380c54cb618020b6d0bb687db415be08df0baf82444153239d12dd282bec2df61efb064e876ec2f76087b0add8281c16f608071e198c29415e20c59052c857243ede17893e5a8310411ea17c0b116c76bcfcea4c2d0fb6834442ebd4c2dbca69be62e85b08c50ed78795419727e750ed09be64173a77f4b816c2ef43b864acd32a6830e4198677cd04629ef32ef9b614d3ca68263cb79a7bcd865c876bab79b0c01041482ef417c6087915d187a0c2d060a99157985d7c1146099d05f385f9c3fce1dbb0bdd821ec2b760a0705bd85c1c3df617a70edc8310453067fc917f2834c42f821f6f13f987ea2959b176d0fb69a3d411be175f0ed782314a99a098f048898332a99b0d1905ce9d88415d61eeb3466c5c2c15160b0b2866cf8dc91c960cd860082a6473a20afb0b7d87bec3b7617bb043d856ec140e0b7b04039c094edea178d062c829643ede3c330b6882bc42f827d890ae4595363caa6c4ca2a6c35644949794d868c982d2b29b0b193b109af54db920aeaa8a6c5fec67a5614d8ed095934bbea1daf35ea834641222098eab26c5d7c133a640d04c79be64177a0be33b8c856ec3b760be7045187df419456c4d85de82f8c881a1daf046293e343b426bd5068c8263c122277193906856ec3efa1dbb05f38228a9f1b0bbd3d8683434db1a762135ea82bac2e160b0b1f1b8263c1532498d0bce87d0c55356d8d85de858641a320b1904c7926343e866c8d064e8e16a931b7ae10edd82bec2ff6468d2d468581c3c0e17bb043d8571c198e6ae0a346c2eecedc20c7aad46c3004e04a76f50fc68296418e20a710fb7878c499016c8d85de82b4c3e86093315d1828ec3c760c030b8582a2c12b617db0bbe85c4c16c63f930fb182bec15be1dbb0b9891c362e8e0d44bd86c300410520bbd05f185d7c133a640d04c79b0342c32720d0fbe87a0c2d0608a305f385f9c102e1dbb0bdd829ec2b760a0704638271c16f60c070fe28bd8c14ca0d890bc485b243f520c410ba885f02e41b0bbd05f18328c57460be70fa19c342d81b762135ea82bacac126528b206c34648169440d843c9003481ea537526fa85864f6c260b504c7500363b425df50baf82674df3277f5868c9526417760c7b0bdd829ec2b8e0ac70fe28599414ca0ad30b849c262bbeb2a0911ea92b829beb40f529ba91bd411f20c592b7a8a82411ce16e70edd879ec2ff6167b3b7a8263c1a320b9d379a5dbd64b867024ab7ac5d7c133a30a4a37ac2ef417c609870423876ec12f608c704e38239cf5c20c170fe28a8243e860a650b918300c4306084904c75a3d61ada176d0fb68237cea8a175ea07ac7d14198a1f6f0f2a832e4a6ea27bb1cfe91dd616462a0906918239c42da1dbb10a454dd6177a0be305038581c3c0e1dbb0bdd821ec130e0be70ae38331c15ce08f90fe28a8243d0616650fa185c8afceb4d35353a9e9d2dceb0c0105de857642b820803194c85722f4eb27bb04588e7f2d4eb6b3504c7834644f764b3522108261c1b0e0b870edd85eec10f615bb0ba38271c11ce0947050b87bec104e60b50fa287dbc3caa0cb93a408237c173a64b5064a833643e6a7eb5060197b843eba085b052d8596c773e170b054585a2c12b61e3b0fed85df412663f9305698244c1aca15a33e5a82a12fd6b0bbd0b9982f8c100662b5060082ef43ea20cd13e5a83104d9f21e3105618c592c56b0a8504798358af96b0c01041487d4419a20c41062487ea2c96b7ae10569942d412661e3b05458296cbdc150b58fae8ee7ac16b0b9d205adbcd4fe6b3761166d9d882de6b762110c187bac13d60a8b0b45878ec3fb63978b59aded84c2694b3585b685db411da0adf046f93f14ba6b51350f7c5b4d62f3a2960a69ac3004177a0a070f03876ec10f609870fdd82b9ce3f209f8a89ac30e47fbd6135b71a856ec3b76098722105b8d62f3a) (ReplayFast.packedGroup 6 0x1f333e1187d3cf3460cc506099dd0c2c460ae0bcd1c22c42c46082f057083444ee860ac92700984042fc627bb1829828bc15ba4aa30b71835346eb6709d0b2852a8ee4a21ee2b951c2ccc3b660b3304588588c105e0ae1277e8344413e617f3067182e94aefa1e2eb451c3154170948a3859985b14dc461db32b919ec8c3e9e1f4518a09d08c126557238fb2824cc3da616cebd91dd88c96455b238ba282b8c2e254b238599824cc3da60ad304f985b3cee8609130f2a832e43b4215a320f693804f4c20c95066c8261c150a1dbb0668856ecf96a6cf8b711c2ccc3e667222bb11c791c128e1dbb0bdd856ec11ce0d872a4c9ce12e447682306995488e3b8615ed24119708af8471f453bf45708e12660d3334119d08e16661f3304f985c4c12261f4505315a08edf860b32a411c7d74166608b127e19008e12660d3304f99bf0e18a61db2a7e1c2cccee861713199f82b8411aa1db3040587b4cfb8675c3261290f0e2f6a1f0cbee1c7f2418521e8904f895142eb871fc9055485ed4d0064a510f86822b416921fe8b8e1c7f2416660b0b0f858322c2e16088b05458206c10b60adb0eed87fac2f961f3b0ede856f412260d730ed987f7417ba0aa90b6e8298c2f7a0d03261287c32f1870801065a82ad43e1948c3856e8acfae1870bbb0fdd85eec10f61f4705239c8d2de8770550fe453d0e86ca0aa8bba1d8c74fbba6b3d2dde9cd0c187e082f2f1e9daf2e68775430b4c87f3cad7a457d042d85c2c12b67d7cbaa1c200481061dc30b898244c168a174504628331411aa578306c08315c3b6e15cf0be782cbc115e0aaf048087c043cfa77bd2ea2977d454120a2f047382b9c3f461dbb043d824cc15f61e0713dd8de4c3c5e457d309e8216ce67a1ed30b85981249ff217eb044d82fd4a6f95783b4c19ee0c8afa56bcbdc1c22d43bae0af706af85cfc197e1ebf0bd797514bbea2a090b1f8239c15ce7bc10edd821eceb7a093eb4c1c200410b60a5b0b8582a2c2c961e1b044d8256c3d761ecb0664989f4890608b5055a85ad43bae0af706af85cfc197e1ebf0bd7977d42b5a2a093ede824fac90727bb06385120e100256bd253e825342b5a1dad0b9085f74d37940838400822c4d7fa08b5065a82ad42d6a0b7d0eeb82bdc1abe173f065f87afc1a0208813c0185ebc1a226e031b078216c14b6170b05458592c11361ecb0f56856b4199217dd26ae93fe42e8a7c7cb701c24fcc0067603842d8316c14b6170b044582a2c1496171b0f6582b2419921df104f88587c680268030672822242c7e7b5d04cf5e00e118a1e230b895a00e3eba1dcd0ae68318c2ca160038fe482ccc3b7a15bd3afe82b24199247d50af4974242be6081d0f195aff610024efd0ade915f4ad7a099905cc87c04abfa0cc93afecc43c159555fd8fe4857a43f922587055482f2c9fda71fd859982f2cba12088b0af987fcc1ad60ba4a77ec200410b60a5b0b8582a2c3b96096b0bf58226c12b61ecb056483324fafa0c570edb8573c2f9e0b2f045782abc3e021e7d3bde821e43b8a0d1135be878bc9efa1f65342296df29efb09f12e0895df62d9e4d3513dd9edf6d7d23792adbed70442d9d6b7d8fe482fd4dcd2537d8fe4857a43dd20bacbebecdd84e47a09130699954f4120616d30bbe515f63b7a15bd0bee82f746e9e170b0565833248faa0bcb0fe5820ace07a088b0b458262c3c960c9b068d822ec84794a7d85d1984f44a7e177cb13ec20043c424d5cbe3ec216c14b61e5b0b8582a2c1316164b044d82cec3d9615eb0ad687ab4d9b20cc904ea82e549ab95fbd866e9bef613e20a1ca7dec2b2c419d77bd840087a6413320b4f0462829e2b77b08ab055585aac2e160a8b0b458772ce3397dbd847382b9c3b76087b3adec2bec3c0e65bd93dd8de4a8b7b511d27e2932f4b23969bd840087f2410b60a5b0b8582a2c16161dcb0f658edec170176bd841795af6166658bd042d85c2c12b60b3b1bb09c8f412260d330481879ccb97b177d365ec5b4c3b654cbd8b7392d143cf6167b2a4c512f6a47a6e3d208c562f63b7a15bd241e82cccee7a47d5056585c2c12b6374f0af99c8f2ee7b0b330be597424151615f305ad9c8f2d67b0a3b28d898672e67b0b33042d8296c2e160a8b059d878ec3b6615f30499554f61666085b052d85c2c15160b3b0f1d876cc3ce6357eb09ec2cccf7821fa33a4a578f6bd8a360eb71ec2314a47a242704ad82d6c2e160a8b056585f2c8fa94a3d86629e7b2e47b37610499548f6118a3f5b35ea508f610020b3305ee9ef043b66094d06b9856b416261e210ba2833143fa1483db46e87f22e07b080105998772c1796082b0b858222c13160acb042d87fac11760cc90ede85c8417ea1df5042182f747fde0912beeec2004a5ba1dcb05e585f2c2e16088b054582b2c1036085b0ff58322c15920cc932ae876f48dba6c590b4682a341982172105c051b7610021f010f3e8d83c2fea1fed044654b761002799d32ae955743e021e7d206e91374f1b954ddb9448216ac9bb08c5298e513768ad22b66bc6ec7f24155268dda7b2857a42e160cc934b487b2a81bb15bd30248216c2e16164b0bf58786c113616232dae5ed763b8a6024adaec5a34151a1713048985d14198a17f526ae876b4119a094ca6aec7f243dd21fd0aaaed6574ccb9655d8400832d4156a088cacaec2cccd8b2168d0b898244c3e8a0d032f62876f48faa1ecd06b9962a42d95665daf62856f28cbb0b3305469c97417e60aad26ce5c9762b7a6049042d8296c2e12170b0545825ac2fd60b3b0555825e4169e549905dd87eec2f76087b04438571c3c0e17170bfa820a4166617330671876cc2ce60a730baa9b6743f5208692e0885b3c3eca0cb936d45b6761a623934a6cec7b8c3db6170b05658216c8fa9799d850d8586c1516168b38cec296c1396451cb0cec78ec1a760a8b04c58296c2b96451cbb4ec77c41191569d86009afa49c027a6104c38361c170e1dbb0bdd821ec2b760b7b0b8385e9c913a0c410f1882ae417625f411b8a82c1476b1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa710f7d821ec100e17c905e487e24c2a5668b85688b1fa8d171dbb05135ea2e3e2617a30f8985c4c10c60ce30fb19c12285171ec51bc95f22e3fea6c0b04265b22e3cda168313ac5d22e1802620b20455922e2b8a30530b6885becf2021e2ca445cd9b43d4d708b8600991a466ee0a4ca045c31042b761dbb057d8de4a9e1733d3042485fecbe020b1ca385c30042b761ea7173d5ac2e3f8e16971e6d5cc2e10520afb0f7d876ec10f60a0704038f63a9a170c01041482ef4d8160bc90bfd876ec2b761f7b0503831043f52160d0b18821342b42168306618ae8aac1708d13b22829c28c171e270693876ec10f615bb050387becd1e5620b8f76823d411a25c0ba129829c2d81708290f1382c9c3b760a7b05038301c7b1d580b840082e046a4a0ce0b805c5a74c5a5500bba79921cac0170bbd0b9982f8c3e462ba305f38364c17261dbb39aa51fced9e60bbcbdf9d0fcc3b761f2705a6989142ea2080937c450fce18020afb0f13829c41382084cbaf9c3004177a15bb0f9387a9c3f4e0a67048b8e99c18820b4d0ef6830f43f120931133d85c742e861fd2b379c20843fd146f3860082ef47e820c410fc4824c44c560cc3109550bce2dca4564be79c7c9c169a6244b679c7a0c2d0617c0ba79c7684d7aa5118b279c7e24d0a544f3840485f22f1e709310bd8563ce3b8a7d92b479c20a414e27a451cef543ce3e2650d30b89503ce14e20c710ba89c352dee750c12d8c53dce16666353063e94dcc2cb644a90b4587ccc3fb645730f8954dce3b7a6669046e87c4c2e2657a9059987ccc17e644a90ade515ce166657a906b9879cc92e71dbd38b9da0a414b551738f1d834cac2e708010410830c2fce71fc90b7482d5415525a73066e8245417e20a41322a569ce180215bb0ba38310415720d44b139dde242b914273854c8d402f8e70801055887ac410420a30ba39d61cc100154738eed87f6c2e16168b2934561ce15624c1d0b58521ce3b426bd5246c541ce10021fc90f38825c41ae20b710b078343c2e020929043b92ecc2d6e0d193e6952ece8b660ae530e9829dc2daa0d153169918a4906a170b0ade82cec956545b3845882a642b8a09113a598776c17b61fdb0b858222c2d16164b0f0d82cec1b36165b295992acc11ba0c530b0e52ace166648290ed954ace2b7a16bd0b6a87d742bee094d0b68990cae9670b330f8985c4cbe66095b05ad85c2c1516085b2f1987cec3eba1fa3259457cce16667d330fd182dcc3b4615f72f1985df42da2170b0fb18592c3c360b3b06a6990cafa676933059d85cec2e16088b042d9bb4c2f361f5d1f889714ad2670b332869876cc2bee5e330bf98c564a4655e3385998266c3bb66ed30f89823743ce6161cbd19c338c2ec6177d2612831d43e195233859985c4c459e09f305fb85e9415da7ed2ba19c5c4c459e4bd8b219cf0cc14ee0c9520198237418a6161d0699980ce62da0d9aa019c2ccc3b661ef325e99dc642b761dbb0b4282bec3fa26499230882fda97a70c010b999ac64c63217fb0ffd8201c14e61dbb0bdd821ec12c615bb05038251c3df60a85310087764e18161d3857295f2283a746a9051d5fb4e3cee17312bc45bb4e13360adb0eed87c4ce5a60a62a369c316c906a088b046e8314cf4a172d384818340c3c3962d38fae93d4c3b797cd3846482b2c3d9615cb0b8582a2c1316095b059d85f6c1a7636a6a469d214c9ea65ee0a869de1a4166560d38b9982a143e6a096324005bd4e13ba0a72a7a9c2ccc10b6165b0b8585a2c12b60b3b0fed87c4cf0d21712a9a9c5a74c6a77d530fae9214afaa71dbd185f8216c3e2617130b858256c16765434bca9c20a415b216d90b7a82c24a2a708e90b965854e1802082905388fd0415f60c410edd82024fdc16653b5ea82a74ae3a0b0b06459c70c2e160a8b042d9a7a284a71efb1a6082132b8a74bd90b5e5b14e3fea4e1d04265d14e166646290f39834ca88a70b7927548d61ab0a750491fad5a14e17126cd4a429dbf54f86a516919cf5814e19160b5b33495fe4e16660a3b0b1d85c2c11160b3b055d876ccf7271715350c56e4e10b60c5b0b858222c3d561dab0efc9f08afb2716e53ac95764e1666546328b1876caeb270a992dd25564e16661e7304298aea4122559938f298c0d2d327171324c9c7f6c6cb631fea8c9c7f246ec20bc30411904642fba0bdd055487b74e09166939fad9724a8d27170904645ea4e173a376105e18208c2b7a0b5b382482a2c2f964962ae49cf8dcd7a96c9385de85ccc17fa6d54aa49c200c14e609e321d45e24e16661dcb041585c2c13161ddb045d99c4a81270b33042d8596c2e16168b059d87f6cce275b230ed951c4e3f920b330faa87854162a161f0554890dc2dd20bd10af485f743fba61c50b85824fc3b661da104a582b2c3bb60a3b0ffa85cec156208c9044582e44140a1ff9052882bc42f560b130b1f820741b0a0b630676878cc18720ad33209827643eea16f9325083132c827082905de908843b760b0714ad87ea42c0e1e070bdd821ec2bce0ae70ae18200aefc70c01059985ccc3b960bcb0be5820ac2e16088b05458262c15d61ddb051d87cac2f560d6b061d831ac117663630ed987bcc15c60c550af982f74ee860b1304ea878cc127e1da10ad18318c100a1e150fc987fd42c7e68a314bf82f1419da0c390f9c857442f4a170933b18313411ea4f630edd8225c2de60a73058b85c5c2f76087b047d87eecc7e14f638600856ec3ef663f0b3b1c5ccc3c4e09270edd85eec1a2e7363864b94d8e2de60a72b1b1c2ccc3e66171504b9827543c660b950ae95558e773e376104ad904642e160aeb2a315258e3f921fdd27a15458e3f92376105e18208cefda7b6d208c5398e3f920b33251e8c15c16160c8b0b8582a2c15d6085b0be587cec3b7a15bd2a31876cc3fba58f905545518e3f920b330f6e941a2f0c7080106c087a6413320d9905cc8315c155e09010f80831f43cfa522324519ee8c3b8a63a2bdd1c7d9419ca16cf066797044122a7b90b1d1c2ccce546) (ReplayFast.packedGroup 6 0x1ddb231485e6c2e267a8b25ec58eee14b6483505458314ca2e56dbb8fe48788c6ec2082305e18595c2cde17b704ad82d6c8232170b05458216c2f961dbd066e823748ed976bb961d878cccd7721790ee551aee2d3a3fd4bd5dc7d743b7a0c5b044587d2c2e360d9b0ee68287418a21ff0b65dc76f4eeda15bcba5dd22ec587554bb8fa2823143d5d44bb846e833743b660a550554522ee3b9617cb041585c2c1516098b0eed82d6c117666dabb9dc5e74d009573ba39d99cee3eba285ea39dc5db4e0157b3b85de8330c3e860d64a59dc3004105275451504859fc11ce0ae70b73876ec10f61e7b057d8781c2cf60c710538824c416622dfca89dca824f3f1613b85de8771441022a0937e25b8ee3f920b3305ca828e495b6483b0b8582c2c1756086b04b582ceca8b60bc5222d82aac15161eeb04ea82c542e2a0aa90ed987ba415c61f84a41dc22ac15d61ddb2d6d859e2807716950f2a87cd2bfb709e304015bf6e86120c4ca7edc2ef497b61679062c83564150a177d0f319835297b70bbd061c834e41a8a177d0af18300c10056ddb8f25878acc2e61fe8aaedc311c148e1dbb043d82bec3f765b9113405c76ec3b641f8a8eddc30cc3b709450af187ee2fdb7179522b057b6e2f2a08890ff453b6e19a237b5053855b6e15da2052b36dc5db4c336313ebd6dd0b6cef355adb84ea85c54acb54adb851c9a96ae5b71e9d2b0e9856ce9b542db84148791cf8aa1dbb05989fb82e9b7635b04009236c7c6e51c106bc85964bc1148db859982c2c19161e8b0b8582a2c13160aeb065d87cec3eb609d5062a876cc11ba0863068987dcc11c647c0b1adc2ccc2e2a565b0b3c947043c720c8b0f4582a2c13161f3b0fad876cc2efa0ae30bd194872c2b708ab0b5585c2c2d160b0b0ee58272ce439565b8f2c830146c760d12bd2dc20a4140e3f3cb52dc772c179617cb0b858222c151608ab06b58322c18d60bc5222d5516e10d6096b358e5116e10020d793c0487694ca520c212c055416e3eda66530fb68bc3cae395f9b8ed082444e63a0c2ebbcdc5b442e09579b8b98907e2cf37173120fc85d1c3b760afb39c5821c43b420b913ecd50e6e2de20aa8becdc29643c2a0b7904558936c1955559b841485b44c9320afb1bda876ec2d523b58b8cdc2e54147239dab0cdd434c3e25419b8fe482ccc2bca1de505f285f942c520b29055987acc73f95a9b9fad912f43eb6729b9c458f8daa537488b0f3658a6ee86615bca14dc31fc3eda6b14ae4dd882ce1156c9b8414831c415f61dbb050392ea4c5f1789b85de85ccc2ffa1ffd055185a8c3d4609a3059b85cdc3c1e08af0aef87bf449f66c92a38dc76ec8e197b1bb6b082ccab637502b068c9346c118a0cc506099dd0c15c20b8b2cb487e2a9a37621b2f0d8788c2f5e0ce50fb28587c133e1df104a9822243c3a08c939f88366abc371fc9280d8961c766e15bd055493facba12401d0f11878542f5e0ce50b0f5886e3c4666691d0785ebc96d6501b1d9b8b03c2b7a170b27f582e2c147663eb05709800aa037085b062d85c2c1116340106cd97ef29fd71fc905998ecdc581e1dbd2f708961c2e160aa9338082fccba1163eb8fe482cccfa96093f0ffa9ddac581e1dbd0ade97b844b0e170b0bae877742c7e0aa90565828ec17965d09044587fcc803a0bf30af98792c2f5616150f0a82c4c3c66161f050282014103a0ab13e39823242ba20b853bf185c243b8a0c390fea85cd43df2098706c3876ec2f7662f927b182dec8c69776b842d8316c2e16088b1a00828ac10a22f36a5b5c7f2416660c292635876f410b60c5b0f2d85c2c1116098b0b1587aac16761ebb0595876ac2ed60d9b0af583074143a0c5304198254cc45624370ed987d64cb8a0a5505a48275410161fe9311a85f8c15c60cb10efc8241298d70b330bae87d7411ba163f3115997148956085b062d8296c3cb6170b044582a2c131608cb0b1585cac10d6096b059d890dc1496176b0f65857ac3b660a5504ea936ac2d8a45aaa6d5c7f24e8e608950f749da728b5717f935a582f14995617393f5587954133e1ed327705faae3f925aab0558857443dd21da504cf9108419727a34ad55c32c4140a1fe905898222416c6099f2210832e4a4696cab8edd9c06299570bd1057182ac4140a0b12a255c7f2416663b371607856f42e161ddd0fee82fa42fd215e9062582b2c15d60a3b0ed982ac4e8e609d5046485cec11761e15050287fe4103a088b04c58587c16261e330bd58276c10560b63056987b8c1b0a47130ee2830e42e6a17d50f7c8261c1b0e1dbb0bdd90ea484421ee70fba827642cc61f530bc1588ae98562c0f0b8582e2c15c24f64a615c216c14b6170b05458226c16761f8b372582b84ec06093ea815c2e3ce7426fcb0f11877142f5d6fcba4e5858643c320919058c87b545876340105e585c2c11160c4b058d8326c2f3a5ba52d25824fc2c7e7df1063185f8c2ca21ead059e8773293971e230bd782a642f3a7c1d04cf9db2c3e8a466106775db2e9e96085b062d8796c2e16088b04c582cec3e960d9b0af59a32c19de774b050e8307415e21f9304a985f242c3e0c9531ea5a32e1666774b050e8307418a609530ed987fc43f2a6608a7a5c76f4ee971f5d2d25858face970d0d2cf651d2ebdc23b3711df56d2e19ba2436b5a5c78543be209d5046487e5414aa1e88bea5cecdc10b60c5b0b858222c11360b3b059582aecdc9608630b8a8237416261f730b7182d4c3eb25b92b725c2cccbac21db30bf182f743d59464b858c896faf497644b0fe45692e3dda3546b525c7f24166666690f8985c4cb71608630671876cc1676170b042d9912e3b7a15bd066e8d36ab097093306999212e2ca60c532e5e5412e3b7a15bd046e9f582ff17082905768c1c4e61616a905689062acf171dbd046e83374406d5b8b8f898218cc0414b8bb72283002e7170aed13c954e2e180208290b5482cc4147a62f9354285ec2eb170c01047385b9c3b761e7b0f13859ec5e76084cb8c5c5714d1e5518b8ae2833448317))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b04ad878ec12660d3304a98594c183e177d066c8274c1286169f12d19f9d411f22cdf15045735e10026099060f8325419b265573f8e882044f763053046f91aec10b60a5b0b8582a2c16161ecb0f1d82b2419920933069982bc42be21709056987e4c17020aa5064482c842d8e169f12d1876ec3caa6160b2abc2f8c2ebe419b27c389eec11be0a07210085b443b7609870f2382f9c11f20a850b5c8798c2e454657849e87684a9320d11304c856ec17761fbb063d859ec2ebe0c1f0edd85eec10f60a7b0f3d83394192a0cd904c38791c3f8e0d670b338781c2e2e0c670b7387e744f761ded05de85ccc9f0e08df0b689834c150a09630f31829cc10060c0b050585ae41a3a08c3067c5165e1a924197294b87684a32e08c530cb5465ed7aa6197b7cc876ba832f16e50572823943b5e0c1f0b4f82314d7aa454d18529d88418f20aeb394bc5c2c48695297b84b8796c131615eb3b1082d143e8a08c5066287dbc3b5e0a9920cd9a25e2f3a42f323305c25e8d7608df3d8b82d143e8a08c5066287dbc3b5e0a9920cd91c5eba8a7480bd8bcebf42e16095b3b1087bac13d60a8b0b45878ec3fb60933069985c4c188658a6b28bc20043f9276e70b38879c412e20d7106cb856dc16ee0cf704078583c1a1e6a172bbd5585e2e660b1739b15185e85e62a091cce9ed82d42f0b450fa28231411aa0ad5043b85edc78660a7706728325419b245e70ede856f48d7608dd0afb85b44f7ce170b05659e19c11921ef714cf85adc41021eed054c829c2f7cf0b33059d9412c9cd21db305fb857cc2e627c55049982a143c7615a3054585f6c122545e785998216c14b6170b05458256c16761ebb0f1d834cc18a61653399e9511aedcf08010fe499a9c2e221f11044882a44132e0857056b8575c126e0b37045b8580416020d293ad3820dcbace577b27b38216c18b60a5b0b2d85c2c11160a8b0b458256cfd8d4f678599876f42b7a08dd05ee918443b66170b0f9d82b6c3bb60a3b054582d6cba4d5d67851b95dec16660b450fa282314198a09570b2b82bb48f4e78670b8585fac1736095b059d97e9c9cd21dbd0ade82374107a15f30499858ec3c76093b044582a2c2d1616db0bed8586c12260a632a33c5ef418ea17f50f865e19e1666081b042d828ec3b7a15bd0699824cc11ba51c6afd3c316c14b6165b044582a2c2d165ec6a3d3c5f5cba8a0d112ef498e8419ca0b5704a9982641a660ae1049d85a2c109575a7859987d748d76335f042d8316c14b6170b044582a2c12b60b3b0b8d878ec94420d33391e879ccd97966a785999e49cccd268a7239d91aec11aa085b052d9ccf42e160a8b208c82cec3d761e3b0ed9834cc85aa58a78b2985df2d14f6f27042d8316c14b6170b044582a2c12b66326b793c76f42b7a0cdd3493890dc3e76170b054582b6c14760b5b2e9398d4ac64f0b3b0b6d878ece98d5d278fa2834cce47a16530bbe8298c8a4f0c4304895e49e18a608dd24b95a49e16661db30af9824cce67a0a3b0ede85c2cb6956e27859982d143e8a08c5056a87d3c169e30a50499834cc2dca0a9906678314c19b21db31b8a87b4c197216ceaa13c2cec1176170b04c58216c10567a4aa413c23743b7a085b062d85c2c11160a9b04ad8366c157615ed0bbe96da46b9d7bc7a01185c4ab78f17ab0bcd8276caed253c786c287b8ac78f0b33399e876cc3b7a41290b9d85c2c1116081b051d87fac1a6617f53b8e5271e2f961f3b33c55471e2ca617ed0af99211afd8f0b3b2f63c5b6c3c761fdb3a635db1e958e0a730baa8778c1a8a5a730fbc8c632958f0c010f4a8258c150a0ad9066c9e54c18821f890ae45d31e1666723d06998314c2ca674230ed95a31e18020bbd045a826d42b6a1db50aeb833dc2f9e0abf0adf82bf42bfa65fb3b7d82d143e8a08c50f6a8235415de1faf0b7282a648b0e0c9d0bce828fcccd2162327c3878fc2da26647069f9926415da5f7b0b7d82d8c2f76091305538568c1259664785999b01c1a66093306298594c888e17ed0ede8216ce67a170b208c82cec3d7654478bbe90b543b654447a82382f742fba6bc92423dc1243c861f0ca823c56f482320a5b0bbe82a2c3c867890a7c3c20043eba17b50ede8216c18b60a5b0b858222c15160b0b054d8366c143615ed050e87c342d1a1e410b1082e028b0f5687041182f0c6ec216230b4e8256c16b60a3f0b8582a2cedaa085b0be59b2eaad0f55070f1f93c1c1a7e173134439cc2c1762379305c89721c147d7c87b5d4834cab90f46bb0fae85ed410b60c5b0b858222c3c36171b3b025a21e105216a9066882ec4f2121e1f0b4e91aec12a67172a783c5a7416667bc124c98216c14b6170b05458256c16761ebb0f1d8d5fcab261db3399e8338c85aa27c8aa83dcb542da20a3f04ce9afec1a7e4993041482f8cd80e0d3304a98787c19b20c9531039cc2c17620d310fd48281c3b76098705f385c8c58b56207841485aa4f00e0c0931045b01e14761e3b0b8582a2c3b960a5b3d255e01e166617330bae827743b7a22e7042d8296c3b76170b05458345c12b60b3b0f1d829cc6afe5593336c5afee2e66738b057697dec15f616fb39858778c3b7617bb068b82a9c81f565fb86b682db42eda1f6d069f878fc147e179d054c9b3ec109a16352c2282b44b81576fb970b94d4c6ec2095b05ad85c2c15160aeb042d85f2c3e76169d3e7dd0464bb261dbcb67dc20a4eb520ced049382c9cd81617bb053d82a9c180e17c91c67823a43c5940fb8539827743c595f7b8b9882bb4a53656dabbbdc365ca6a5577b8599925ec3b7a15bd2414955ec2e161ddb051d87c4c2e2609330699879cc18860903284a555ee1666095b059d876cc12e632db24f4525ee1666085b0b2d948142e16168b04ad82cec3fb673f8bb3ddb6ecd8f63ba1052d8596c1516168b0f1d87f6c12660d330b898310c2ca6481cb63dc20043f920b333169921ec3ce20b71049491b4cff75487b8fe482ccca6a60d2931dd9feee3b7a15bd046e920a43b660b3b0b9d85c2c1116) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x529f8599876f42b7a0973264f5727e19b21625053b5327e2be61db2ba4fc2f14123e0ce5066c823e418720cb905d282e7ae13f0a5b0bed876f42b7a6901258f57c7e16660a530f29972f2ee3f09333a0f834cace3f080106448332414421da4b58fc30e44b454b1f8599857cc3b660d73229382ccc3e660d730f718244aea3f08010fe4879c412e208c90b5b5647e11f2691f84c38361c3b7617bb3d2d8251c2d2a7e54af0fc2bec2df61efb0edd85eec10f608c70f6382e1c114a08f9065c82092a43f167b38c55887e6f266be9104082c8c1a461f7910b65d07e183e59930b4f5907e40920afaa20fc3004105216910f48826442e6e0d57068882ec415f616fb0edd85eec2e8e08e704a38a824a1821dd5041a829142ef21704a9f7dfc744f7563ef85038781c3b76087b338e5b7be3f920b332ab78217418ba0a5d0b2e879743c6e0d370ffb8303c2e5e09df0f9f87bfc3bfe1e290b94832cc2d7a085b062d8296c2cb6170b044582a2c2d161dcb044d8256c1b3616db050d878ec3fb65d6f05a287d14118a5d271100859bc12660d3304a98594c2e3e177d066c8339418861e430f5687dfc2e6243c30bdf83444fe3a20810b769920abadf1f130b8996da4508a177caab7c20043f9246370b0c8786412320d19058c833542daa1ed532079933c1a1a45af0b88822a4132e0857056b8575c126e0b37045b8580416020b97238782444ee5e0ce138379c83c3c76093b054585a2c2fb616ab14505c1be2cae63a10ee292ebc12660d3304a98594c16ae177d0bce8274cd63242f3300c87d5a975f0a3b0f1d85c2c15160b3b0bed87c4c2e262bdb28698255c8e2e0836a2d7c20043f92532f346c9753c8e1e2e170b38879c41ae20d970adb82ddc19ee080f0b078343c2f6e16b730e98f0cc3b8a0a772457828ec3c76170b054582cec2fb61f130b898af6ca1a60877238b857da915f093306998594c2efa179d04e99ac6485e660190f3b5dcbe17161f8b042585c2c1516168b059d85f6c127636a6a997c7f241666087938e7988bc13ca0be50bf285b5c1aee17770ee78257c3dbe15df0bef82acc3d66098f0f62900bc122253f7057282394183e169f04a98c2948a9a0d33063c9ca5c1475622f970b9c83c2ce20d970adb82ddc19ee080f0b5b828ec3c76170b054582cec2fb6179d15ed941ca805f1fc905998279417ca17e50b6b835dc2eee1dcf04af87b7c2bbe17df055987acc131e1ec5048894fdc15ca08e5060f85a7c614a454d04ac935546516729704555c73e3f920b3304ad91c3c2e1609e505f285f942dae0d770bbb8773c12be1edf0aef85f7c15661eb304c7828ec12220d3304a98307c15ca1ec529fb5933e9f1e7f4f04ad91c3c2e160cd706bb82e2cba9e4b4f34075fd3e10025e4f049d9c03c2d16084b25a785804160208e1043c9de3a969f08013d879753c5c2e1e010b8082382ba9f1fc905998279417ca17e50b6b835dc2eee1dcf04af87b7c2bbe17df055987accdf1e098eaf27c7f241666093306998314c2ca6177d062185b4c3c8617130eed85f6c2e160a8b059d8286c3b660a8d04f282f942fca0cd70b6b835dc2eee1dcf04af87b7c2bbe17df04c79ec3cdf1f41370ed753e3e2fae550ebbc7c20043f921da13d8785c4411520997042b82b5c2bae0937059b822dc2c020b010beb91c3ce41e0a3b0b1d878ec1276170b044582a2c2d1617eb059d82cac2db617db0b558586c459e1f130b898af6c146e15a328698255c106e0ac52b6d92d142df61efb0bdd821ec3dce1e170ff39519c177a177d053187e0c148616430b398200c3e1a770505da8316411b20c252fe451c3ec61e0b32bd87c7f241666550f32949943c3e52630f84ad82d6c2e160a8b0eed828ec3e767bc6aa87c7bdc9451650f8fe482cccca521f2922f39c83c14761e3b049d85c2c1516168b0bf582e6c167617db0b0d85c4cf4661db33a19823742d79720f8599824cc1a660c530b2985df42da60c430ed998f04f005640f858597eb4f01f170b0b299df22d01f7bf737fb9c03e3c76093b054585a2c2fb6161b1a585bfde12660d330b2985df418867aa93c015efde12b61f5b0b858262c3d16406ca9fbc3434ab5a65770fb794bdcddee095b06ad85c2c111608ab0eed828ec83520d6b061d82de43e260933058185964daed6ef7a45b878ec12760a8b0b4585f6c2d561f130b89835e42f4661a8a97bd3ddc916e0a3b0b1d878ec2e16088b0545825ac3b5617db26bb87c4c2e2617a305b185df453163f930b4f82bec3caa6caaa7bbc256c1ab6170b0445856ac3bb60a3b06b5830ec3e261713049985e8c18864d7736bbca62c2ba54d778400825042c821604b2bbc20042ff261b73e3b8256c2eb61f5b0b8585a2c13160d2b04558266c3bb60a3b231487a6c3d161f13069987d74174609532404825d43c822f52be3bd22dc1476163b0f1d824ec2e16088b054585a2c1616096b059585b6c2fb616ab0f8985c4c976e0ba30bbe8310c2c860ba53c0485a7c90120c252db652ede18020bbd046f8298c60a60c03058182bec87e21dbb2c05856ec3ef608e705208200c18821e310f0698b52c36f78b7046f8c14c15f61efb0edd821ec2b760a0704039d2dc2c761e3b049d8222c1516168b0b6d85f6c2d561f13229482de2e96f0d330bce8254c8a320c1ebc5bc7d74b66e40b7245bc34cc2f3a165313928e16a816f1e3b049d82a2c2d1617db0b5587c4c2e260d7905d1986a2b66f080104ad85d6c3eb6170b0b458262c1a5608ab04cd8776c14761e9b0f4582de43e260d3305818254c90125a0904608bd4a826f087937cc85b943b8a39fd0bce8bf2c604a5d34a31bc7f241666651704f2857943bca0be50bf28335c2dae0d770bbb8773c12be1edf0aef85f7c2c520b29055987acc8b2e098f205a82d143e8a08c5066287dbc3b5e465731eb92f5c19ca0c1f35ebc77c478654bd7ae6b9e75c8d8a175eb1ebc2c2c3d16170b04c58216c15b61ddb051d87d6c8d765d26bcebdfc744f7651d7235d91c5c11bd51d7842d8296c2e16) (ReplayFast.packedGroup 6 0x80b04ea87f74122a2320f220c34bc167ee5810bdf6110612be43defc20c20043d029780ec20c20041502b780f420fc105108266e90b89621078f020b32f820c7f24166678932049876f42b7a16dd2414951cc15521db30b8982154517e5bc6e7c0c7cb49326ab810b896de062d02e5810beb65e061002098153c0f96043dedc781edc082fcc13e6315b0ade76e06697e0b32cdc0c7e543da63572d5c0c78bc19c6613d39287ce0610520bbd046185d0d0702a38185de8330d2b018381860c825b3fb030cc3047c6f60617161f8b042585c2c1516168b04ad82cec2fb6d581849dbda032b0308c30ad0796063eda4aded2c0c2d54e751c5818686972fc1ada0b6d0bb6823b4b57e8a81161d82af5e3031dcb0be5820ac2e160a8b04c58776c14760b5b045dbda03bd034b3b347f67a0610020ae314bf9a28c12420830fb40c2ccce47a37610699b6a043b6616d304f985df412060d12ed40c2ccc10a61e730bbe8310c1a258a81e2408a824bbea0ae7043d8781dc901a2818fe4af20410aafc81b5949abfb790309d5040282e133903715f04998275414760b150b8587aec486e080aca40c218cf37de4818ee289eec9675c481a57f877141a22169d3dbfa82033103179d06277a206130e0b870edd821ec2b760a070f7d978fb21030c013cbf82ef34103167f738085e7c900a0c0105de87fd586020c4d0f7c827e413720bc105c19d2fc1005e701dd80bd404109e87018ef8ab0056a01bb01868f909fc18021ff50626b0c043df209f904ec87b643dea0a270edd8bd3386030c0104c382e1c3b76087b0add8281cf9e61efb13dd903cbea03179d3ec96d40610021fc904a99d7fc3c66647f046482b242c760a8b061082224111617cb31ff82aa43cd60941048a82c93c2030bbd040683034100641ff1a2d8239bbc03086b04b582f142f49ae018fe4824cce47a082304098256c1ab60b5b382485c2c11160a8b0575826ec2f9609d5040582c54f6d98a018400828ec2c76170b044582c2c1536095b06cd82e042bda177d0af88594c3c39ac01859987b4c13a61db3382487cec2ca6e4018545991fb480388010b85828ece47a0d5b0bad8222c2d160d6b0535ac0031003086b04b5ac006178a0ba4e800c30f411399001860085f4c1aca15c70ee382f1c2f760a7b0f3d82eec10ce0cfb0ef38259c18821ded0ad08570c18da089cb1ffc200417020b0b0b8582e2c15965790baffc2b2c2b96170b04c58256c16760d3b1bb0834ccbe3e0932b0ffc7fd4189941ff86009dbfc17795eff851d974142c754effbd2a8339aedff08f50fba8af52cdff409d0fd451bfe2e167aff851d824cab5ff1df105645abfe7b9e1ebca57fc2ccc3e665f7f043187714d1fd7cff8699991fc14760d3b054585c2c131617cb05858572cfcd168ff860082ef41a227f7f2ddf9e5fc3ddd7f7faebf827babeff63bf05ce834449afe1dc52ebf9e6fc13dd7b7fabf489eec140e1e070edd821ec130e1fbb05739b782baff610127008e9fa9aff0c0105de87714b77e417f3cbfd32f4a23a4fc53f3f87be411ea1f7513a1505fef37e1eeebf3fc3004177a4cbd288e93f1413f26a7f062682034181a2d9eb53fc349cb08a087b064c87beccd15427f8f1385c9c3b761e7b0add8239c3f0e491cb23fc2d6c3c76357ebc3fdfe4ca37e7b92b43fc77149bd1487f86008261c3f0e1dbb0f3d856ec2e4e0c41060683132ef7f08010fe482c2c3b96439b05c056efec2024e01171f94fbcfd7d53bf8bca82aa2c77f0d113edf50efe3e061774bedfdbafc193a41bf0bce8313c3b8a5de905479e6fe2e2a0c53046e9eafcff2651bf865d8fff41a6541bf8bce8213afd7f0a710598885fadd7f56bf0b3f963cc109d56bfb29f8313c3b8a62bebd5fc314c5c755abf8afb82fdcba8a1dc5068898afea23a4fc5265e9b782b97f4bdf331f95ceca17d74bf847391a2c3de964bf8ede8fff410b578bf9bb08208c17860b5b19009b2eaa17f08010fe49d4fc3ce209710afb98cfcd67e48df0b4e994fc2d6e5b3f841192cfad67f0c9d399f52cfe17865218b99fdf34c2f3a16b6b19fc7684e9427d3f85ce82b24aef63ffd05655d4fef27e553f8b4e9db9aca7f1dc5229fc2a64b495793f8fe482ccc6ec2169d389fc2d6cebd2411905458ff1c938d5e3f93dd92e2adc7f7a9305ce9558aec7f1fc91a9b82ccacc7f1fc90b0c8786412320d19058c833542daa0d113def9b0fc713d5c3f8ba982c92d87f08010fe4879c41ae216b70ee2920fc2bee179d2d25520fe6ec2095b0b85859ac2f3a7d93181282fdcc5e209f9063183164b93e0876bdefc5a74aadd5bdf842791c5c151d4bdf8ee19237ae7bf0cd929efc32e411f163dfb35d8b0ea87bf1fc90599827942bca1de505f285f942dae09cf0ee78797c2bbe0bdf0bef858a4e1be695f2d6f8770c8dbe5df53ca68263c2f3a4616a36fc5d7c153a6deead6fdcb7c2ebe4adf84ce9657ae5bf1dc53ca68263c1622179d226f827542c320b1918129ac7c3df144df857585c2c12b63761246fc5a74dbdd70df85b685db43eda68f5056f8237c2ebe0d110ee292d149f8a511d2c8e8307ceabe4b3504fc87be42c320a99062c830e4131e7f3515a15d57e2dca098f068c9fcd4d7ad795f8af882b82b2bf162336f75a57e2dca495fbca68263ae2bf0aeb0f7585c2c1516095b0f1d9c8f2dcbf16f73b2f5397e1532619ebb2fd1e7c2f1d565f860082ef42f321f99042c8295c176e1f2f046787844b23d425f8b8582e6af8bf0c0105de85e643f3208590f978233c2c5e092f0b989566ad0bf1733045f82afc2b7e1e3f069f9367ce7161de328d482beaef3f0add0fd18be7c3b79479f85eb822fc8d3e1faeb5cfdc67c16654b9f8eed9b67cccd1539f846e8b73ac73f0c012b6d91c9417824554b6cfd46c458754d9f860082ef42b6a1db50f1f82bbc1a7e0ac52fbd5267e3d8a7f8ab8cfc27cc18867048b0cfc771410f26f990b728e7f2dd3f170b04c582b2c10b6082b228e51a7e3c2268c6bd4fc2ef417c6430104018b68c2e45))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec91857587bad612209eac648c3004177a09b50eda878fc15de16d132458e15c3c59f891cb30acd8571c2a3117188aa2474e22ff10e448c216c14b6165b5848c5c2c1516168b04ad82cec3c761fdb7b407fc461666ef116df0877cc8dfdef118fe482ccc3b66173b045d8222c1316179b0415bf2034e231fc90599829542fd209e90ed982cec3e76170b054582b2c10b6647f0464a4c46103a1ebcf188d179d4a21a31184008254cebfe1df1304c834cc11920a3b0b1d830842e16088b0570821ac3cd60941300e6944618021fc905de82ccd16c2efe10ed9a47041676173b0f9d822ec2f7a170b044582a2c13160acb061582bac3bd6099b0eed828ec2f56179b064585a6c105609d504999f9a42bda0ad304a18310d76c20d130ad1abf04140aa281179b87714155288110eee834f4143a15f1057087f05482215b50eda834fc2e62166d0f538269c3b7617bb057d8581ccb79a4118600a2a042efe16ff054f8597dd102511d065c8880c11f18811840083004177a17330f5e9b76c2eba17090610a338415c28a810520acb83dfc31fc90599a5785b7c2170b051d834cc126616530af985b4c3d7a177d066e8a8dbb7c31fc9059982c2c3b960a9b0554833743d7a15f305f9824cc2c761e3b069d8222c1516098b05f58366c2fb615cb6bb08344cfcd20d035db06578610021fdd0f5e85d757dc2170b0b158256c3d7642d50bbe8594c1a667cff069da6d84131615cb04648308415c20d4145006fb8610020c0105de82ccc2e660acb0eed828ec1a660933040e82b4c13e608c905648344c2e120c210ad182b8414821dc54670a2a0565c317930bbf85bfc2cbe1e550b9887fd4a23a0cb90f3283105d9c31dc70ad0b338614f60cfac670c3004177a09b50eda878fc1b3e162d0f2a832e4d7420ca6dc70c7f2410260bc304118dd84e092095b06ad82d6c2eb67a590b858222c1516168b0ef58266c3c5609bb0be587a6d76c2d761055482955cec1d761866e827c45ea5e7618fee8202d36c208330af68787376c3080106a085dd336c308010af882d24cde60ae0c5b0c33943eca081ed9b0c2ccc3e6608dd06299e1fcc8fe0a8b04d587eac3dd61f9b052d8576c2fb615f90f5eb65841786376104ad8356c2e16088b051d830ecf921d961840087f2416660d333e7f828ec2c76170b044582a6c17d60d9b0af6820f4d6520c1d05f4827541a820b730bba82b841a2617bd051094f1b2cc308010599b5e8568c21f33046e8314cc8fe0d333e7f82a2c1476163b0fcd8296c2e16088b0f5e82a6c1b3615ed041e9aca4183a161d0444835043be2545b051082b8368c308010fe482ccd580287010499828ec2c760d3b0b858222c13160b0b0ee5821ac12d60a9b059d8366c2b960bc50ed99f9a537021f950af6828849dc20ae13bdf82aa41a820cdd050e75e8616660a1305e18dd8412b60d5b05ad85d6cf4b2170b044582a2c2d160acb0b358266c14760cbb0f2587cac2f560d6b04d587cec14d61e9b44d082f15f3421db3560087e5548024ee1570099c7c2e7215f94f407e68611ba0c533d5f87d542bda671f3caf85873134309530ef8878cc11921ea52d10ab0034343425f359470687b282d8417c20b91050882169d51508770cb3da162305e18208c105e087f053f828fd2982177d04ad8356c16b6170b044582a2c15d6085b065d826ec2f961f3b63209f3eb4543c8c10417821fc14fe0a3f061fa53048e761dbf36f7835b416da08ed05df877149f8a4cbd288e82ccde1421ddb0bed85c2c1516095b059d878ecb095f0a18599b74843e6608dd0629834cc1476163b0f1d9fe4c2e16088b054585bbc10d6096b05cd8256c15761eeb052d87af56642177d75908344c16e66b2904ea7ac863fc60c433d5f87d541a2a749ed990c2ef41806539f040183454123e0ce5248e83365fb01dd21da9085b9419ca1f650fc78247d0e020b9eda90c2004177a0b33681085fe5b84291c14310828ec2c761e3b0b858222c15161eab04ad8292c3b5608db0f7585df4dbc20c030bd18594c10060d13066182b8c2fe608f90efc8275418b20b1504828220c3e821e50c310c2ef41a66093304a987b4c123e0b9f1623832e43caa08f904ec87b64100637810ba1876ecc8320afb343f77086177a1f830401a90841a66093304a98274c123e0b9f04ec94f7b48430bbd0599828ec2e160b3b0ed99b7842ec616d30f41a720411f21f952bac74086166616ef0b68977a52f8217bd57e08344c1886176320e9824cb5f830a632bd485b6c2da6088b0b1d824cb2f830801060082ef52382c5c1051d858ec3c76170b044582a2c16161dcb04358256c3d761e6b0f7585df41806165304018330c2e8608f940e08316419b20ad9048f8310598821fc10be29f8241701c5c18599834cc1266165304f9911541a25e9c1859d87cec2e160a8b051d82d6da38358a706996470616661db338249e03c167581c1841482ccc2e661ef304f985fcc17e6353f38af824cc13aa45e70fd8828ec2c7616150f5e82bec2df6170b044585d743b7617bb0ee5821ac12d60a4b05158281c1a2e1dfb0b838589c154e749f3f3989eec14e60c250fd48258c15d2795322aa6530658761dcb0be5820ac2e160a8b04c58776c14760b5b045dbd903918308010fb6b0d041b021e9904cc8366412021f010f3e92e7c3e26171375a0824641a320b190b6a8b0ec3b96170b05c58312c2b56081b051d82384cc32168d0bda9d14bd6830b3345a082dcd2c818b41eb2093dccd49688412d919024cc78e15bce1a0c20041666e581065a82ad41a0208813c619192c10360a1b0b8582a2c16760a5b0bed876f42b7a1f1306b99a49bb2830b3304be835f411260c93054985a4c3d2609b30ad987cdc121e09bf0fff829f42d660c7f0fb68588c133a5d6531ef828cbec83082f061fbda03ac83cf81742065906e5d24f7304318cde38c830b6d0bb68284c10260bbf0edf87714997a4fc5288e9b7843f920b33067287d94123e0b9f6620876cc14a60d150fb9827543dba53bee620c7b4c3f2a) (ReplayFast.packedGroup 6 0x16d50ee29b7bc3b86aff17a80828db5fe3179d1812914fcf4c2083724a88318c12ade7f18ee2a9fc6dbde1dc31bb08256c16b6170b05458216c3e76f5012825828dbe7e30b97068c82e74aef6c8915ec082f0c104637613a0e82d6c15c20a8b0ee29f4fc3e76504b0ef88f0fc146e45bd05ab697c70882fcf12e5fbe7c62dca0ce50b5b829dc1a320b9d3aff9d47b13e30b370b07bf3c363e31fc905998317414ba0d2f059f87cfc3dfe1dff5778a7bc63cfe176d67786bbc7cde2cef18b4ea3bc62d7af6f1842d85c2c12b6376136f779bc61ada0b6d0fbf87714ea8a4cbd288e916f4d4fe90812c4085c7c2dca0c9d0527834643d7a0a5b05458254cc8fdfcf18400a110594e21619048c83464163216d5161d8772c179617cb041585c2c11160a8b04c58312c2e9615ab058d8266c10b61ddb0ff58326c16b608bb5bb885db4157a0cbd47b8832d43d6a0d01060e8287412a61ff0c7b8de26d72e2f180dbb8ec5c59ae2c7713c4dae5c47efdc7718400822d4196a0ab50b5a87ad416fa0cbf0f5f834041102087d0b3e82e3c2c7e16e50ee287bb4ea8a47172d25833bc193a5b1b2dc5735c78ae208b5065f87afc127e0b8f0b1f85bb5e321c571bc4dae5c42d3af180dcb8c5f3c155e1f0f330c87d3c145e16e50ee291c5b62e3169d6b38b39c554e217cf045782abc3e1e66190f1787d3c2dca1dc5310f739c610020cb50b5a83404d005d67184009f7c490421fa30bf182f0cec7e16bd056697f64156a1eacd538cdd84a1e5ca718400b5345fb62dbb106c087a6413320d9905cc85f3c115e0aaf048087c043cfabbb17a3885bb43c5df47185999f7c4a8420c630fd18216c18b60a5b0b2d87d3c2e16088b054585a2c138a1dcb04b58786c3db60b3b0525876ac3cd6171b0fc587b2c15561e3b0fed876cc19c617130ee1a9ec43e1e0b9d3dd198e8b4f6316e53f8e9e984f6c26d34ddd8c7bb4145ddbb1f9d8b2ec42d3ab5314b6872ec62dda093ec5d8ec4c48d75f3b1c1d887bb42c7e169d71d8d264daa625cd55f9860ec62d3af9b0fed8f04c5336208010b4e9264df3620cb50f5a821f42cfa85310b898338c166654274ce8876cbf3633f7f31a99464cc97d99b18400836043d320d990be7822bc155e0901063e879f5f1621f0f0b7285a75f962fab13ef88318d9f021f4f0ee182714fe3a61013db09e984130e1dbb0add9c62bf563eab10ede856f419ba763ef558c2ccc10b60c5b2eb085c2c11160b3b0b6d876cc14c60ce305ee94fe3f9630b330f99afcc4145eccb10ee1bf4c39963257f062d8222c3b567c230fa782714fe3a61013db08c14bf1630b3305ce9264dbe621f335f988d83c11ba0c53042d8316c2e16088b054d82fac1b361775152d6fcc6c27a7df0ef98dbd0c6c1e085b062d8296c2e16088b05458232c3b96162b04b585fac3c360a9b0f6d82cec3d7624370525876ac3cd6171b06cd85b6c3f161ecb05558286c3c767862fe98c2ccca2d21dbd185f8296c3e260a8b0f39945cbea6368c70bc76d4c6e016d53185e18208d0a62a5319bb08b56cf17d85318400822d4196a0ab50b5a87ad4197e1ebf068082205b3a1b1318b2d9024c2d1688410fed85c4b826308010b4e999a553a246bb0fae8216c18b60a5b0b858222c151608cb0ee5858ac12d617eb0f0d82a6c12b61edb059d87aec14961dab0f3585c6c1b3616db055d87e2c3d960aab050d878ed6fa298316448822d4196a0ab50b5a87ad4197e1ebf06808220410fa167d6ce8a67442e2640934420660c610020d810f4c82e642f9e08af05579ee8cf0c60d4d47e89cba418a67b933bcf8770c3e9e0b9104e294fbdbba18fd185999258c3b65b7d18400bb7441a9a9dd104cc836642f9e08af0557879f43c5e1f0f0b7287714153293d16b208770cf6f993d1b9748314cf726779f0ee187d3c1722ddd1b080829c33ba3376138057b74610021fc9065a85ad43d6a0d012f1083074143a1dcd06318254c18d27abb0b28767463b865b1acce8c237418a64608d4e8c20050da2789b4b6887a64173217cf0557828bc3c5e99910ee2916f4199e09530ef8834959da3166b0f3585c2c11160c5b160765b463f920b3333539c4fc6ec186d18400822d4196a0ab50b5a87ad416fa0cbf0f5f834041102087d0b3e858fc127e75450ee296c6c8b7a90810b0f85b9412a60d3305c7858ec3be25888ea68c200418020bbd06b682db42eda08ed45a8822d4196a1eb5065f87afc2c7e093f3aa287714d4fe45bd265e944752102161f2c40878d42dca0c9d183882e3c15f61dbb0fbd87fd4189a08f50fba8254c3be20c41040187874126215b90ad0a0a441b358b51bc4da46453322169d6448bb245e3020b337c2887ccd4aa2376104ad85c2c1476bc510b7283394433e168f0f698254c3c65a5518599ad1441476163b0f1d85c2c11160a8b054d8256c3d760d9b0b6d85f6d5ca20cdd0f5e87fcc2be60bf30af68344d39025b6905316b9463f920bbd0554890dc14aa42d50bbe8300df8a21ed3040582d8c3b8a6e5f5e28878d43baa16e506278213c1a9e173139c5932f410060afb0b5c91c6bf8a3219f5e28db97d15020d4f0bbf85bfc3b8a8c51854c85e74ff15b4518699824cc12a60ad30f698867cdcbedf90fc28c2ccdef221db3059d87cec2e160a8b051d82d6ce47a37610569834cd23826e5f04a98274c433edf91c5408353c153e165f054c85e74eba9f791846e8314c3d7aeb910f8a8275577220d3350d0828eb77230a131bb095d44f57deb91840087f24155217e904ea834559b22170b0ef58266c14760d3304118dd842eb6168b0f4d857b4e1d1cd91840082a6c12b615ed1bb0834cc2c76088b0fa58366c183a161d066087fc3332317cf055787c3c145e1e2f78c8dd5142dca1dc548406464610020c0105de82e75b9221e9905cc85f3c155e0a2f0f179d5143b8a9081353f916f4997a511d0f1a8333c60e20afb0edd87fd4189a08f50fba8254c3be20c41040183494126215b90f3593d8d0523088b0b8485b2c1191dc91dec0b2245f121)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dfb0b1382a9c3c2e080713dd85a755ad21f8f0b7295a742e6676c73fc56b5a6177a17337cb4ad1a4123e0cd9064a9787c150a0cf304c18234bf2d30ce50fb28247d57520b9ef4b4f85a5a2d2177f0b7fa45a42dca8c50e8b4f6aa522d3169d6f34785a6177a1733055185a8c3d46260f06bf779a7b4d2084f06278353c2da26a7f7440932f4a23a17310ffaa5aa4b7be75450fd887755c0d1da6985de85ccd50d2089304c985e4c116e0d0f055785f7c3d7e1dff0bbf85bfc2da217310fd885bec2f761ec75c3491264153eb4698ef88254cebfe3c33069982324bdfe1ea55a806e1a619ca1f65054faaea42cbda869cb549182dbd024b3b0eea833943eca8068f034c2bec189a1dbb69d4601a77f52173173d46fea618e20afb0f7d876ec10f615bb047382e1dcf521ff569d483133cf530aff0fcf82c7c146e0bf70fbf824fc15be1e2f55d4dd7fc3be2b5011e1987a941191d3a98600af6a42f0208f5067a8c57ca5827cf2ded4c3004177a0c412d3982ae42bc64161057c7d6a618020bbd0b99826d43b6a0aef069f878fc147e17310b68a32443f620afb0b7d876ec2f760a07055389eec125a0af3342f706a7c312f6a9045a8575c19ee17cf04af87cfdea620b9d7e647daa735920d0d0b4ebc2a32d531e3529f779aa610021fc906108208411921fe9373476aa62dca0a997d1498fbd85522a0923ba87e342dce1f790f3d88204a43dc2a9b5f49e984130e0d870edd85eec2b761f7b0ba382decd1e60b8d04c6a92a415b23b60d254c300418820ab90f188568462ca0bb12fa08ed6413120c4527a07c2a61002c329065a82ad42d6a1eb505be8275c11ee1e5f059f832fc3d7e0d010440821f42cfa0cef6ce8a67458c520b8f7e24834cc3f2609530b0f8339419b20c9529f79787cc43e474b049f8216ce67a170b3d8d70ca77a520d2f7b788ee837a5308014a94bb8a43d02160f0687821dc8c6e5b3f631485adb2a5308010fe482a043e2208a9059b822dc2c020b0153f8918dc172e1dc305e18dd84787e095b0f7685c2cf6fe0b8b05658339415c25aff05ab7b8a74852f629055785f7dd451f629f614a58a4115eea28cb14fa8a43e9e1f0f6314c5b9415326896fd14cc09465527a61193494083d4531fc9231b82f0c1046376104ad82d6c8232170b05459209c10b617cb3824876f43fba3dcef614c273c2bbe1f6f04c785b9415324717046f99cecaadda4298fe482ccddf920be504e78577c2fbe46370ee18208c6ec23b9f04ad87d742e1608df0695859ac3dda7b7f06728307c12a64f6cf7e4c20043f92f1c97e64822bc155e09010f8087d3ca7de47170517aa624c43e1e2f3de09264c10b60c5b052d85c2c11160a8b04658772c2c56096b0bf58786c15361edb059d87aec14961dab0f3585c6c1b3616db0fc587b2c15560a1b3c3182b8417ba17dd3ba182b24c27a0aa906569c273e3930ce50fb2bf32410021e9904cc82e6412021f01066785b3cd08abac90b8582e2c1596166b042d82b843c4a15bd27b28294c8faa763f38fe6eb263b96096b2e0866b27b082f8417220b3d242dca0ce50fb2bbd25e692df494a6487e3c105efcc9b6f78dd84773e095b05ad904642e160a8b042d85f2c3e767058ca64c20041666e5810b1187a6413320b990f878333c2d9e20a50529a6e043b660b3b0b9d822ec2e16088b04c5859ac1ad6082b3dd177d26133a0b9d0fc77bd26187e099d4da473d262d3a9b4973a48577c2fbee84945a479d27f692db490557b960414fdfb498457b960410fddb49ffc4a2d2336931e5f061f967b51f1278c2c5a4f4d25e69309cf72c085d7ba693a3490f87b96043f1da3498400b71243d320b99041787d3c2c4666691852b3b44199e0cd9064abf1241a661f9306299787d2c9246bb042d8316c14b6733d0b858222c151608cb0ee5858ac12d617eb0f0d82a6c3db60b3b0f5d8292c3b56171b06cd85b6c3f161ecb05558286cf0c59649851785b45e49227bb05038781c3b76087b04c385b1c198e449939ef82093e493738b05d8878bc2ba23b37042d9ccf42e163afefe24c28ecb2d21e3aee24f96042dde6def0ee18dd84773e4e0130808256c16b6170b05458216c2f9678bf28c98d1fcfefd9849b0f69b7bbd0930d497fc487f2416660be50bf28273c3cbe1629059482acc3d664e5effc4c200577120cb5055a830fcb3da1f0d47c4c206c1436161b0b8582a2c2d161edb059d824ece13e0932ddc4c2a65ab12f389041785bbccd4e1dc32b4e7ce261002e5810b1187a6417320a2f0fa78c2942da20ccf066c8dc542d72310d3d4f8c37415ea318d3ad075627531285890ee18588cad3a16eec2c4c2004cd4e46bb0f4c82e64a9ba6e26d4c4c28ec3c76170b05458296c3b7a48c30ade786261666097d06be8224c19260a930f49826cc2b661f370487826fc3ffe1fbd0bf785a743c660a3b0b1d878ec1a76170b044582a2c13160b0b0ee5825ac16561e6b052d8572c9eda1dbd0ade8327c19ca0cd96a44831fcf23a094f054c8dc5418720cb92cd8752263f9253ef238b882046f260b7f2c7082bfb71130b3360d083435ac12097d06be8224c19260a930b4987a4c136615b30f9b8243c137e1fff053e85acdb212cb090b7285a74ed766b150ee1877141532ab09057f9499416fe46bb052d82a2c3c761e32d584db01c3c65cb0984a783464173a5bc50f198770c14761e3b359e85c2c15160b0b0ee5825ac14b630570ee2a9424f49646bb057f82dfc2dda9080d284c7f243eca0a5f35c29bb841551d90986b682db42eda0aff05bf9d5143b8a9081288e9a9fc968a45bd0b7296204193e094f064e878cc2c76088b06cd87fd4189a1df1394a7582610021fc958f8a27c5f012c4097a0485a04115208b70b0082c05b0120d6d05b685db411da0a37041b9d5143b8a908122de98e8416ae0d1905ce9d7fd7b020ae12d7f7d026100284417e78826041a1ef9f162c0710263f2e09b77e787e0262bae0cf77e787602610021fc952f887c44115208b70b0082c05e7e216e50b4eb9fc42c32) (ReplayFast.packedGroup 6 0x1dc1057a82f0515720b89042482e7d713209d50b0a87b1414e24b45057d85bec10061dbb0bdd87e0c140e0d170b83ba7043f520ae9638c8277453bd8ab98b99857242ff61ffb04038d6043b7617bb043d87e0c140e0d170b8387bedd382347f638c82f54186a1ef3625c9bd4c15d1a4b98f62ba2e389730829050387c1c3f520a3d059882863d1731fc90414829c415f616fb0f7d876ec2f76087b050382dec2e0e0807599c82e24109216c90fd482e7c2f8208695c4c83164155209d50b0a82ba42eba1ebd0feeb1c65ef2291c1059d834e42e1608ab3b826cce6105215c90404828243f52091f0b7482cc446426c9b048a90913da73c1d904006b4e7ea72cd39bb3da34e615aaea28fa9cc35b416da1f6d0476be8e43f5e096f05b787edc10de0c8f0637829bc1532b139047a87fd53ab1b139f44ca04e542720b455d6c684e7d922f1817f1c604e62c6abad8ff1cc3004eea21fc90add944743b7615c50bfd87abcc9e633d3358c821a42b5e09af3f6d82aa3f47308c50f11b2245d922f1813c4db8c65ea620c010b9982f8dcfb2167f0edf85dfc109e0a99701c87fd43d8a7bf321f9820d411ca0ae50edd85e7c1a3e7cf32145ae2642ea208090b7d91584b81617bb0f77833d41782170704a38285c81aa0a84f01cc7fd43d8a74d5384591bcc11ca0ae50bcf9d7cc1a3eb8990edd9158415f61eef3f5f831c3cfb30bbd54ec834d415320c990f8c89eec3f1e0d4f062796114140e160725a2944743b7617bb2c4082bec194e09a74aec9d6a43eea08f504019b3542e8609310f36820b43f6195d9860082ef4101a0c0d15d18310475560c831a9d87eb43f61a9d9c66c829fc3f1e0bbf0400beb6414821ec53fc5b076611ca0ae505cf8247d7132095304ea834cc1476093b0b8585a2c1616096b0b5582e04ea620a2521f87eb663d8abad9860082ef42e662681288e9fe2c15f60c410472876ec121a09310fc487e9c14ce091727b1877b4e6aa0b1d0f618782c3fa58cd9dbccb19642dfefb590fba823d43d8a24776c6c85834141a41feec6cc7f24177a0a4d15d18330c3e861f8374e0b1c643de69759047282b943f3e0b1f0fca827548ac2091504f782aa460a616e9057d876ecbea9975986008fd0418821f89708c89303f6b30c016aac85e04177a9d590506a4d642c9a2ba3064187b14ac1593598f138349c3b76087b0add8281c3df61ec525c567566109a620b0593858d414f66c0b0603913cbaab30c0164ac821343c4e0b27123b876ec14f616350add8301ceea20bc8e4acc3004177a0a0d0b06831042b761fbb0edd821ec2bf617fb0f138329c789e08a71f2085d341906092d0568993cc9a161dc9057282c238cb30bbd0b9987fd524b20d9305c9833f413faa79939aa9802c3b761e273b9d6496618021fc9482c823d5d13217090fc482e24c9e60c4120ff8eaac10d215bb0fc182aa43b76e9c1057db1c642f621fdd052a857443fd2162b0f1585c2c11161ddb051d8356ded0190598600936a4d8a61e270593858d43b760a7b38449f22c2b760c07578c975542f91b79986a78313c3feac79953ccc7b14c415c7998414b06654332093170cc876ec2b761f7b050387a9c11ce0d1776cc936a4d8a60d2705ea821ec3df617b129c582b443f51ed99841482ef42e661f75040187e0dd382c7190f79829cda33217b10b7d87bec2f76087b0b838349c149af3810fd4826544549d1998568820b4c489e199857d90a2b4333fe990600706661802de997f4cc31043d8a511cef4cc2ef412629c990426829342d062ba30fc18330c2e86e9c1638cb6a643b760afb0afdad263b5334f63238585c243c92082d0f4785ec571321ed30b7d824cc2f760a3b0efd85c2c1a120c256f0067266124e0d270bdd821ec3bf61efb5a4cc782415a217b0ca4cc5c2c1116095b059d82f6c2c76f680dc4cc7e542f2af79177887a26618020bbd438c83104181a09316b8c876ec3ef608e7578c858d4b9366a7f51c0821342d060802d78cc2f24180e0a7b0593a6c641499d719857d85fec4d02163505e471c6750320b32c38cc56eca23a1dbb0b1a8ebcb36330c0105de821342d0608f504018310419860931109578c6618020829042085dc43ee20cf10b8787adc13ee1df70bfb82a643b9217fb0603876ec14f60a670593be4630a3315c52b6d7e466177a1ff526d485c748e3216830fa18ae8b1233176d04628788ce015d1198f698202b22334fa905de784663b766e54d08cdc66cdc75c1198b4ebdfa302330c010414821e575d208410b3885dc43ee208f104cb876dc2eee0af706078783c161e170f6d0cb960413edda198686abfa418ee1f450b4ebdfa57b02b3e9640c87add683282190bb6a94c304331df74b6882db42fee1dc5054c85724100e087b0f7d9ce2b6833556f05b685fdc153215c90bfd8301c3b760a7b047382c9c5412773ad40cfde443b65c819e7f4bf32416da966104bb879541972ffe9053293bfc5411ffe98f2a9108419720987107f829935fd309c56bf473fa6198a08ed27317dfa63daaf181161d75fa62d3ab3e979f4877dc2eda6def1bb08256c16b6170b05458216c2f962c3b3c5f7cfa63e9ad5e8d9f4c5b9419ca1f650f5b859dc12ee0d197e649d7fc3be208ed0464ad40558021ea5068aaee447865d5e9c774a7ba42ceea9e90f6a82b55d45216d10f7682db4dee617f6d4f4ef605e3022c3b4b6882db411da17f77f7487adc153262732b6d7fba72cc2a3116f74ecd8571c19ee9866c832543e4a642104fc63ba63b862a092ab78239c1ada0b6d0edd85fdc15f616d12d8c6eba771120b450ba287d14198a1ed5046a82b5583520d6d05b685db43eda1e137ad4b33a3f9d30bbd056c8274415f20a850b5c94ea399d3c0e90fb785bbc12ae1f4f0bf782fbc3fde15ef043b833bc3dde09ef3aa2a42048b7a6a7f265e94474b10216e50bb78327568d20a8ee074fa5a4105e17bf0beb85d7c10fe0a7f0f7b830fc3b7e0bbf1a9f831fc2da2511d3e2a87ec415f616fb0f7d876ec2f76087b050385d1c1a2e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd33049985c0c12866d88f112db7bc786661d306b682db42eda0a7705fb857dcd6321ff50bfda41643b7608f568ccb36e3c84b767b06b682db42eda0bf70afb82a642f3a1ff5482c823d5d1328139327982e24a3160ad1043bb36e53b726b19053b6ff161a3208c8efe2f0465c08a0b9d67f4adf15d78a97c50fdb6df17cb02086f4be2c788c118aa7c5f2a2bc605168afbc5854585f6db78b1f3b56a29c873d78b08010fe4834350a8a767b6448bb2457b02f18106b682db42eda789b45a2a9515238a0c2974e2a598413e20ac90464830843d1208cb066585c2c11161ddb051d8356c2e76f680f4e2f951415161f9b0bed87ced3a8aad451f1b647163f920aa90b74bbb15ca8a0a8b0bed87ced5a8a41e0f762c2ef43f5e0b6f0537831bc3fea96617f74856bd66c209af0bb2aa24413aa16154c6282cec3e76e9c10b8582a2c3f060c8b323f9f9a43f261ec5353f92d142e6208030fba831343d0684c5057087f043e123aab046487ec415e27bd50b7d6131610020a410f2091a4d1e8998c5840082ccdfa8a1db33f3487f743d7adb4505c0829043c820d41046485c251e8a170b04ad87aec85aa8a0168e063d1618020a3b049982b4c3d8a511d0b988795418821db9767099b53b68b1f097354823241256081d720062d1615961ecb0ae585c2c1516098b04ad82cec2fb69544fea2c2c2c2e161ddb56a2675163f920c29236c6b51616161e8b0b858262c14761f5b7b40655161a76f680f2a2c322ca199a5458f11b1517af42dee8c2a2c2d14118a08d5056a952ec3f5e096f05b7ac5143c26fcc8d8a2c20043f9246375a34835b416da176d0b09826bc14de0c6f064a85cc4d4fe4b45288e85b44f8aa1fb1057d876ec2e8e09c75222856bd17f20a3b0b1d824ec1a76170b044585a2c13160b0b0ee5821ac12d60a9b06cd82aec109615cb05e29eafcfcd2671f560082b841a82d761277082aa3488b0c0105de879542ecaf04530ff823d43eea0c41040185f4ccda9f04585dea446410060bd936a2781162d3aff850bb6a94c4dbddff85d69c822c56f0a1fb70f5b823143c46505b0bce827db6f0b96790686b5615f30a95853b3db2245d922f181069a82a643e3227bb06b682db4191e178f06278213c140e16070edd85eec15f608fb740287fd43d1e17310fd88eaac3c921db90ad0756163c468984cac2fe614ecf60d6d05b6ae6153101f9858462a2613730b767b3c4db2245d922f18178c2a26162f3a0c8ef8c2e4fe42f3a178f06a7a0614109da1858ad5a52643b558185fa42aba15d00a1e8f0f24859247555ae858b9885ec415f616fb0f7d876ec2f76087b0add8281c3d4e08e705bd82a9c1a4e1fe74642820a4a5f20c01041482ef417c61ff5048e8792412da0c41047a987fdd9f21743047491fcc3e458c85f40287a3be90b1fc90414afc142da208d1056882a3d110a0d9505ea82754e9aa0b15337f6a216166209311d556221789721dbb70cc6c216177a0be31a90b0214c7520aa4e042deced4702cce10ee36fc163feae8050f47a3c157a0a1ec525a263c1618021e2704938349cd4fe1dbb0bdd821ec17aa0c350ae2856ec3f4e0a67068bb12e42e0e1efb0547877b5780a0ae90bd882bc412629db941026f41618020bbd0b99b1015ac0a15d505ea87f541aaa511d134082bec2df609fb0edd85eec14f61f7b0fd38299c1a2e1707064b8309c3bdabc05053982ba480760af10547a76e42d1e16090620bb9e412620d330ad087e4c2f725394eb02c2ef5740a178d047a87dd410060bb948006e816177a0c4d7c02876ec138e1fa705338345cf6761ded04018320d780a1ec5239260816188216090b476f0162e66175d04ee87af414e61ddd05e982273e80b082905de87a0c19060a8328a982a93880bb8050eddbe01615f64b1cdc02c20a4140e22fd625c7a0163f920b335c4c8275517f20a3b0b1d85c2c11160b0b0465821ac12d6095b059d87aec2ed608db638c87ccc3da64329040087f241552243724c48202c85aa0b810ff185df4aac2165305ba8220b17f30d3304998594c18a6a6f8c9fcc30042c6a09350eea820d42f3a178f06a78213cd4fe55db25a2944744d020afb0b7d87bec3b7617bb043d82fec140e16870ba38231c138e1ea70fd38299c1a2e0b7b0efd85c1c128e0aa70be3a53e4188209310606a1be5dcf20d3304998254c2ca60c530b4785d943d1ea6f98f698274ce09186f9860085a85d5f216d105fc907e3d5f3082905de824743c920a4904b6859b43dca1fa97a7c82ba42e4aecf90fe687dd4bfb65616f67cc2ef4189a172d0ba18a433e9f3173304ee8778c14e594f98600820a4177a17810468823d57af2c7790bb2831942d1eff7930ff85924123a47f30fd48200c15d2174304ee90ea3fef30af1041482ef42e6661ff0484a76e42c92091d047482a3cc73e096306419524b8ef31fc905de87a3c1292fe790ffa824742dd20b3130ff825b41552b8990ba18275410060b15064182a14151dbd79e4bc82bc59af21ee50b04b12e39af308290b9985d942d1e1ded0484a76e43fea16a9047482a3cc73e09630f31829ccd4aad000e4bcc5f05fcf217650fe2987fc177a47f315d18330c3e860b64ff3cc7b943bb20bf90b989c76bdcf30c01062087f0412620c0d71dc830e49ec596798600bed25cb021f8f0edf821bc147e0a7f054c823143c46767b6448bb245e3020d6d05b682efd8b72c0790b1a87754106a09c90f64944744d020c41057d85bec12621dbb0bdd87a9c3f4e0a67068b85c1cd9361733056882ba42eba09dd0f5e877b414e61ddd0486822742c16096ce03cc30043d8a511d13409d35418820afb0f7d87f0412621dbb043d87e9c14ce08070414877b43f12090d27b1857241872e3b90699824cc12a60ad3048f8227418124ba8f1dcc20041476093b0b8585a2c161616ab1eb9676e63c2a0a5904a99f21b9b730c010bfd8201c3b76087b0add87becf1e60c40e2dcc290411a2ed3944dc6e6e6115616ab0b8585a2c12b60b3b6ac0626e61802082905de85ccd4972) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b056d8776c14761e4b0f15835ac2f360c3b0635820ac12660d330fc98254c2c3e0bc55daa835b416da08ed049f87f242ba616a567aab6e0418620d130f628298c2ff2acd50f5e83374155217950ff4827542b4a0c053b826b3563f926b29069e820f413aa0a1d0af48585415e21da5061ca835415f616fb0edd85eec188e1747046387b1c17f208252bcd877541949a0d59340937a43c6a0a070f03876ec10f616c706639d0839eab1fc905ca828e413aa770506bc8769411b20ce1058a822241551bb558fe49e92c2b7a17130ae9820f4d65215e91f87a2103a6ab1ef342aa824fc19da1ff50458ae554133e1ed30499828ec3c76170b054582cec14b67e2970aa82e3c1532179d68926155616da0ce334c96e5563e5a1ff544aa82e3d82aae1552414625561532179d0424a416411eae898f0aac3525e9cac1558fe482ccc3feaf85505b1827cc2fe60ae30499828ec2c761e3b049d87b142e62170b044582a2c2d164b45288e9a9fc2c96162b0b95ab3942ed60d9b0f7585aac186216e9061482754bdb61fe904cf822e43caa0d7905a48787412a608950bfcb22549bd21fb1320c876e47555f855f98a85c2c2c561eab05d587aed59cace15467285ba414aa1df90afc8267c101617f90569a9a541a6a0bd5061a858d58f2a0afb0f7d876ec10f615bb04738349d9129c7958600820a42e66f69552ca857441262a8850fc2830e41aca09c70ae382f1c3b7617bb0f3d8329c17761607043382c5c12ce0c410fd4877b414e608f504ee8227410da1e2cd2cac20a4177a17b1046882b4475561fa95c028581c3c0e1dbb0bdd821ec2bf60c870b638789c17ce08fb0ae38331c15ce1e090ad0879942f72a8950fe27da562e121e490ff48eaac2ba217b0d34ad2d14a23a6a7f644a89a049bd217d5051a878d419320a070b038781c3b7617bb043d857ec190e16c705f38571c198eb4950b84879243fd23aab0ae887ec3692b0bbd408a8799418721fc50fc2857443f6208d11d55878242f72a895d8429bf6b912b0c01041482ef42e660afb0b7d876ec2f761f7b05038345c2e0e1ec7055389eec3f520a7305688265413ba0ae90578a76e42c3e17650b048310412621e490ad085ee410061f757a0283133e62b0b330565822ac15d6085b056d8776c14761ebd0689824cc1a66175d040e8568c14c60ad30ef987b4c3f2609535fe282754133e161f0b8485854180a17650b3c830e53c2a8115057d85bec3b7617bb04e390e54ac2d81159340937a42faa5a550b0367856166a0bd52d2a9585b9c2b164b0b9582eac3d768ce504cfab3942dd20a55040582b4c3d8a08290b9994475702a175d0f5e8316c14b6165b0f2d8222c1516168b04c585b6c15561fdb0af58344c13aa0a630602859e41172297f75f282bec3b760a07068b9bd4c3f51b815860087f241052d1e514bf82e142ba21ee9061cbaf9415f616fb04fdbcf943b7617bb053d857543baa17d50fea8281c2e0e0c270fd482b4480760ae9067782bc53b72161f0b04831043c924f62f5f2d37a531ca16070bdd823ebe7cb0c01041485ccc15f616fb0edd85eec140e09c7068b85c1c4f761fa9053982b44132a0ae90578aff142d961ecb044582a2c1b3617db0f0e8344c3f2609530ad19585c2c3e09350b0492f53a3cb0c010414822e42e621e557972834cc12a6161f0bb2b6b9415f616fb0edd85eec140e09c70b8389eec3f5266d5056882a54a7aa0ae8ed72d37a43f6216071d5585eec2b8e66d4f972c58ec3c76093b044582a2c2d1616db0f7585f6c2d5609d506899a224ee09ace5a80d9836468018ce58fcab4463e9cb0b33069e87f742be60933051d858ec2e16088b1a008366cdf7998e58ae8830c410621fb1042a82e1475560c390f2485683c1cb08010fe482ccc2e66d2650f4c826641b320b990fcb826dc3b6e17cf045782abc3e020c7d05a7823143c4677050455832ac155616ab0b858222c1516168b0b258772c2c560bab059d85b6c3dd60a5b0bed824ec5876169d0499834cca53e1f9306b682db42eda1f6d0476878bc145e082f0629876cc3de69b8104f9877cc2be616cf068982e1413aa1ebd0ad18298c186216150bae833742ff21ec50b988795415521fe90b84a69942e6a27bb05038341c3b761e7b044b87c5ca6c59a65b64d89a0415a20afb2392876ec11ea3780e932c20043f92e125064087c44192209970aeb82cdc116e0b0106948595db08208c50f118343491be0d6d05b685db4146e08375432858641a32f12505cb6a1962d3ac89150c2a2d141666c92557d28776c2fb6170b05458256c16761e3b323f9212c1265afa5859987fd5674a095b06ad82d6c2e16088b0545828ec19961f3b0499834cd17f20c530f44876cd7f8a15f349886ce961666bca504ab85b442b8a4b4564d2b1695eb4a1db32bd482cec1a26170b35cf9ebfbeb4b08dd062987af4c8fe083d054587e6b8b4b17bd0b29a4704c8fe08dd054587af43f36083ce4d2c20a4177a0b330b9987bcc3e66c2a50bde8300c2ca6c5c10401828ec2c76170b044582a6c1b3615ed0b988578c3f620afb0b7d876ec2f760a07068b99c142e0e0a87055389eec14e616a904b1827748aaa639f334a820e3854b177d57e085d8c1a25bca585deba4942efa1f83559282bc43be20b574b9285d8c2da60933051d85c2c119617eb066d877d416860d390f6287d5c3d124b45353f85d9419920803063c87dd42c0a0c4d0b0a82a0c3d060aa50b6387b1c3b7617bb050385bec9bd197258599a52043b66173b0f9d8222c1516179b323f820f52621ab2585998232415929db95292bda041476163b0b858222c1196086b054d82fac1b361e8905e2857b576c20d394dc087874143a09730ed9694961676173b0b858222c14760ccb45fc87a23d24b1e590bd182413924b0b97054cbc4962f3a1ff56892e416411eafad8f092c20043f92dfc50b38879c412e20d71067b8583c1a1e17b74bc0823143c46169d45a2aff142d6ee4250b0c85b542f3ae224ed12c5f6c15160aab0f1d82de41af2) (ReplayFast.packedGroup 6 0x984d7e64af633309bfcc90bcb7a13618020bbd0bcc87e6414ae0bb705e787cbd971a767b72c0830bc3b8afcc9044785b94153208f904c382e1c2f0e1dbb043d829ec140e1efb0603aee342f3a2340ddc6c7bb42dda162f0497be034acbdcb8d8ed0a4e342e9efd35398e95c63271be5813c6078e3613ee838cd1c6f34e5bb1abd8cc1c6c21fc14feed8cdec6c593dbd19dd8dbba18304cdbdded8d8fdfb36335b1b092336f7736361002de8d669c832d43d6a0d010440821f42cfa17af0462afa34187e1e23641abf4c43b42b18d048882e3b631b0b333ba19acf4126609f30ed982cecdd3e08badf46e5a341665de8d843caca356ceaf68d6746db7bd4a6296d0fb46f5a34ce96c340eb46c3444187d968db3a59e30c10360a1b0b8582a2c16760a5b0bed856f43b7a1f130b8982fcc7fddb28d8ba282b556ceaea290688bbd23851b080106c085a643d32099906cc8315c136e1db70ae785f3c165e08af055787c043cfae88d046282d3da11ad80d0ed0adc33d11bc08d684682d3db01a1da10f119af53a11bd80d242a82c44133a082ee046e5434169ed80d0ed093a641a2269ed3ba1820bcc63afd3145a06dc3616661745274c9acf41a22549934f6824cc1a667743041787eec13e6087b0f0389eedba1a15bd0ede94a7c12e60b3b6dc085c2c9f7a763eee86c216c14b6170b05458772c1436465cfa86c7db4105ed50d8688b60332a1b1fc9043c82315341a0d6d05b685db43eda1e2f0517820bdb01a1da1048887784b7221f0f0add87eec3b76087b3bde82bec3c0e08ab055585aac4f76170b054585a2c3b960b9b0f758296c13969d450554ae8362dd23aab258e668363c46ca0cf506c7a74823a5ee0e506dde542cf18a0d8be59614c7075b20d8b26829343eeae100f106c7a74823ae545054585f2c19d61f9b0f9db0cd5a81ab80d613a630363d3af40d8fad9ca6cf4b1d40d8fe482ccd866a1ebd0ff985fa42ca9f80d86319f7c3701b1f95359476036105217335b3a8217412ba0d5d05ae824dc101e0a0f059787b7c2e7e08bf04ff82ffc2ffeb9f50686bcfd43cdecbf50b4ebdfa5c7ea16e56cfa82d143e8a0ad50ef782a646552305304bf85db5d451cbf5864ebdfa5a7e9f3f584628788d72e9d3f5843c85e75c7eb164f67f4b67d4168a1f45056a877bdf9920d6d05b685db43c2608ff04bfad1a42e6216d10f8f87ec419ca0cd910406e7d7cb021fbeecfaf6bd43b861e231bb082f0c104616230f378256c16b61fbf0b8582a2c1716085b0be58b0ed9dea0c9d0bcea9bd39deb169d537a85b952dea6cbb4b6865bd616da7585047f69bd62c9ecfe9371f82db42edac544ed7aee5d43cdec8f50b4ebdfa48e76bd812bbd825fc1ada0b6d0fb6823b411fe1fbf0ee2a13d5fdd2966145b08317c3fea758515048339ceb1617bb0f248599c163984f58b2785b94153232a90638824c43fea748ae47ac3275efd2473b6448af605168aec912bbd835b416da1f6d0476823fc3f7e1dc57f3aaf5d410021fc90599bfba52cc28b61062facd8551221ff504eab15d42faa9d75311a822541592bfc50614b28d41842a5250f44876cc119615f3237f6f5d616d694990bb5675d62ff21731065c859b4e1861ea704d3876ec2f7609870673944eb8aeb17311bc99222c2cd9b975843c85a75efd2473b6448bc605168aec91282d9d9ec3f7e0b6d047faf9d5bceafe758bce8593b7ceb9e756f3afef15ca899e758b2782a65d00a1ff5062f823949e15b6758fe482ccd0232dbb5062e829742cba1e370ffb8303c1a5e0b3f0f9f857fc2cdee44104628788c1a1a169d5e3ab09d61a32e5451d2d87af378eb0a4f06a4822c41532afb5047282b9410be171f0b4eb11d43cfe176d4778711d63e9a09530699828ec2c76093b0b858222c2d16095b0f3582fac1b36084b0b55a5ed42c3a0c1d26aa85b542fe243bf659a859e35f6b179d4f7885a74dbde0b6d24cf87dfb2f6b1ebd052d82a2c3c76093306998274cb14ddbb58fe482ccd7a6a15e50ef282f942fca0cd706bb85ddc139e1e5f04af8577c17be17df0b14876bde69208c50f1183434a99a098f5cdab16d411be176d246f716d7d66a1eed6cda82b7b736b08ed2ca6766d61532fcb50b1a87754106a08e5057292d144d02169f060f82bec2df61dbb0bdd85d1c128eaab57d5a828ec2c76093b0b858222c2d160b0b04b5876ac2d56bab526aa7ead62d3a771edd5add4c49aee1f6f0b68aacd3556b080104ad8356c3eb6170b04458262c1156166b06b587a2cfa61fcb58b4e9b7bd516a095b06ad87d6c2e16088b04c5822ac14760d6b0f45834cc2ca6a3350b4f9116c65160a410bcebeb63516b48b7051d858ec3c76093b0b858222c1516168b0585825ac3cd61eeb0b559d884197a873506128f0cc12a664890bf887dbcea6215c52db685a7b0e6b179d1c2d87e0c2efa165366c87acd616da48ded59ac5cc49fb5cb358400831e414420d39067085df43c825c3ed19ac7fd512a9c3358fe4912ec1665fd35ad4d9234b7a6b0b33451a825f41afa0893064982a4c3d261f37048782c3c137e1fff0b59835bc118a1e230b19828ec3c760d3b0b8582a2c13160b0b0ee5825ac17360a5b0ae58b0ec85366b1506b682db42eda0aff05bfba8d42d3a721d04a782a642f3a1ff544aaa416414be08f5244485c25d131ea359390820f5946b169d306c628d61002e0e5045a832d43d6a0b7d04eb823dc15ee0cbf0f5f834041102087d0b3e85ebc118a1e23641a830fc3eda099d3c618206c1436170b05458772c16760a5b161d9f8a3906b0d0d0b4eb5f542c7e176d3974bdf5517620b330f0c824645876313f1a009e24c2e16db81051d93513efabe3b130108b0ebafab0b330fa6a37543c320919068c8b0ec68020b8f041585c2c3dda098b0eed828ec117609330699af754127e0b6d3010879cc3e25bdd585998314c3b661ed30ffaa2554133d8dd5f2ea8314c11ba0d33301983073cbab0b3369aa876cc1676173b0f9d822ec2e16088b05458262c17160d2b045582bac1336))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72db0f2cb88342efa09d50b21830141a25de1d840082e75ca8a8b456d12ae6e415160ac90664835e416f21f3b046082c855a8a0b80dd0ec3004177a16990bcc87e6410b20857052b856dc176e1dcf0fe787cbc2dfa1dfd4ef685d3d003aceed06868788dc03a83ed044782a642f3a891929a982db4125e169d78c0b2245d9220be3740287b3c67a60c07053d82c9c102e1f233402780763b425f9b43f68223b003b16350f1a87754106aaeed0476835b416da176d0497858bd57da1da12fcd8223c3c4687ed85ceb6895e3028b4572a282a2db789abedfef68233c3c4683ed04478239415ca1ecf0567a8464cf3583ed85cea9f13fbdb08293d6d85aa49db59ded843cb3bb41a1ab9ed0b7283395979a088f0567ba1359fd2bd8105b685db5fdd1b9ed84149e3043b8a08f904c382e1c3b76087b050387bec4f76aeed06b682db42eda0c710497858bc1662668b0fd46bbb62d3ae84ce776f9604185d8eed860082ef4168a17450fa282315a9da16990bcc87e6410b20857052b856dc176e1dcf0fe787cbc2e9e08cf348faf3b4185e1f6d72d685b94acbdbced86868344411f21e350b72b2f35e8da0b6d0bb69f17ba9db84ed0b6b8797c3b5ed50d79a4613b731da0c5705a7bd435a8d998edf8768275c3bae17af6ee6a71b3e1db0c010414a10b5d6da1f810b8885a443d220d97055b8795c1aaebb6d43b69107c1a220a99286aa34e41ada1fb1057d88124a181876d8feb87db5b8d9bb6d8f1a9107d36dbe5810feb7adb7b01aab6d8ed0bb2b396db0a3f0fb6b2533e6dbe5810faf6cdb63d3af40d1fad64db618020a99199468db63f2e09cf614660db6105208794eb6876a5b0199d6d841485ccd085ad80d0bd4827943fca0815060a8285415ae0b770ae78357c13be09a90bd987ecdf8da0b6d0bb687db411da16df066f87d7c3b8aae6d0fa2823bcc7de173159e69907c5c7dae6dc216bd9b4ab0a8c4cfb36c2f8c127a842d05918a82411ce1dbb0afd85b1c3f8e16170b4b8342c3e6a0a9906c782e757b0208d37f74b89b6143e08a5065287b643c11fc6d8b4eaf1b71a72ce8cee36c2a751a719c6d845a8775c3f9e0d5f76e6bdeb3e8db946d469cba133a8db1f976146651b61002a86d0b4085c442faed86d0462a61b3b0dbe86d4c36f54342cade86d843c9d9eb50db1fc963d6821e4118ac94d7bd6b34e41252751f056587b2c2e160a8b05cd8256c16760a5b0bed8fd6cc535f7adc2168775c11ee0af70b9f87afd9b19c7adcdd68775c11ee173f6f4685ebb375bf3ad469c8365c2f6ed50d0f7b7ceb7a75a0d97674674eb610021fc96ed6b91343ce209710b5ba2d157f89ddad8bdbb34e33b5b0d0d72d67b6b61a321ed505cb85e3c3e1e098f05278223d6b99e5adc35682a75635a89ad4d568323c2f5e0b4f0bdb8595c3b5e9848c4d6c5a643f9ee580d8d6c23157d5a1699042b856dc3b9e1fcf7e9a8223b7d5b9ead0f2fafa333d5b080156c687a6413320d990fcb8315c136e1db704e785f3d8d5b0b2f51e661ab61a5e0b3f3bccaaf34149d9aad854eb2ab43cbef348e556c2005a55a0a810b40b9603a55b842d6146b9604116a1dd7047b82bdc2e7e1ebf5946a0f33d95b852d068687db5d15a80ad0b4c8215c2b6e1dcf0fe785cbc2d5e174f469c878441b3a088ef456c279415ae0b770ae78357c13be1fdf05d7a34e43c220d9d06c7602b71a5a1e117396bbcb417fecb2cf796f2cb410ba0937040782cbc3dbe173f55968593bce5b171106cb8315c2dae1dd7069b832dc2f2e0d9d469c6acb61b3aa38ce596c2ccdbe92cd2d5e968324c152615b30f9b8243c129e6b3d0f196f4b7b082f8414da4bcd25851ade8ce696c57fdc8818d2d8bd782d3c2f6e16570b37835bc3b5e0a9d669c614b6e3da862d0fd785ebc169e174f05d785edc2cae166f043787abc3cae1fb70f37876bcd1b209112dc8856ec3f761dbb043d82bec3c0e27bb0f4ea8e3416da176d05379926418dd862d8600834444f3e299f0af0820444b3e78c10beb85efc3ebe1fd70baf87efc3dee16ef0417831042b761fbb0edd821ec15f61e0713ddb50b43d3ae38cea16c2db42eda353f05df91f243b7d842d85de85ccc2ffa1ffd055185a8c3d4609a30439831cc166e17370b078783c115e15df065f87bfc3ffe1efd127db1f34118a1ed5469c825bdb01a1e1106888793c1b3a087ee3e6ed735cb02087f6c06b3a34173a09110f276af361b3a6deee5e6c5b94173a088ef9e6c2a2cc0a5b3cdbd309bc04130ef44d218068f363e021e7d744660f37db9addcd5ae6b3633bb9b1f6d6a86830fbdb9bcdcd0f4e82e3b9b9bd80d04ce82c44187db5cd8400858643c320919068ca27343bae08f706af8340411020b8f6c06876847b4189cd841485ccd019a9acd040a8285416ee2c3b0ee585f2c10568a0d0b8582a2c131608ef0eed82d6c117615c51fad88b3ce976313f0b6f8337c16c617313cea66b361802082948668b0ec3b9617cb0415a28342e160a8b04c5822ac3bb60c8b05ad822ec7eb622cf189f87c4c16c615a3222987684ca52d80d0b4887a4413221fd70b1b8355c158a3793057d85bec3b7617bb0ba38251c603d90cd86cb85addb01a09114bc060337ae9a167106cb82ddc101e160f068785edc2d6e16e562c0a9e03ae9b2c3b0ee585f2c1056170b05458262c3bb60b5b045db55343dae1f770eef820fc175e0d8f0b72877143c22f7e91fbf8dd8554e20c9d04ce85b7c70760cdf0faf823bc65528518eaa6f9605d29a51196c0682adc3fae1e571bb0877147076441ef4a6c5e5c91b2d80ce4a6c22d417ae0cf70b7b82d7c117eea4d0b0c8346458761dcb0be5820ac2e160a8b04c5822ac3bb60b5b045d9b97d141a3f5b3a5d85c4c3e2622cf05b19114c3b424d9ef526f3a35f89ae24d06ce993742f1e1da1346364937049a178ef126c7a742f1e0a3f4126c2445ea61fc4d8fd7b31341a920a9d051f82c45ea61cc4d8f4e85e3b189b0ced59067d1362bc616b90edd85d1c2c89e44dec06be13413ee0a3f41c67e1361622) (ReplayFast.packedGroup 6 0xb770fbb8573c179e0d5f05af8277c3fbe083f7648b2245e302e8050ffa87a7c67a608490bfd876ec2b7608e7578c70df63d8ae97d7ebec7a753d7a09e5056b82ddc2b9e0d5f04ef87f7d181a3f5b4f5e8279415ae0b770ae78357c13be1fdf492eb1cf3d2fb9ebd0f6b87ddc179e0b5f06c782a65f37a1dbb0add85e7526d9817dc216a7af43dae1f7705e782d7c3fbe083f043c877141a22836d064eb49f43b86ba7d06c782a64f6f9ba7dcf5e8279415ae0b770ae78357c13be1fdf5ec0b1513a4fb842d4f5e827942b9e0bcf06af82d7c13be1fdf041fb16f41a92fbbd150482c8c11ce1dbb5ec0857ec2d8e1617041485ccd3d7a09e50ff28305415ae0b770fbb8573c1abe09df0fef820fc135217b34b30a8c4411a6e26cefdec3004105217334f5e82054142a1ed70fbb82f3c16be15bb0ba383104157241f8fddec20a42e66842d4f5e82794182a0ad70f6b82ddc3eee15cf05e78357c16be09df0fef820fd7b026be90b9887ec411a296610f4f96b048842ffe90af1921fc3c9241fee2dee7af42f3a0d8efcdec20a42e660be3049ea7af43fca08150bd987eccd615b1bdcf5e8279415ae0b770ae782f3c1abe0b5f04ef87f7d71799ebdd35e85a6410ae15b70ee787f3c2e5e16af6f2eb04657439a6bd8600820a5147a1f810b8885a443d220d9105d48365c18ae16d70eeb834dc196e0ab70f54b79741162c4bd0ed0bd2f412220d110bcb8795c1a32a51cfa5ec7f5c3edab5cd398eb96b43c221e56e25eee2f536da0d0d745e6e2f62c320d196b8ea2733d17b873d06a482e7528dabd81492e835b416da176d405e8788d8e7980bd8f2b877143f620afb0f7d876ec10f608e705c3a10b5fdd296610bab8235d16c2613ae39ecf8ddbc39873d8b99824f42f2e0a994a9e8770ceef60d6d05b685db42f621637061b82bec2df61dbb0bdd87a9c11ce0aa70bb3bd4f43c5a092d057985773ea7b0bbd421687a34d915953dc216ab8f43cae1dc50b72909cc15f616fb0f7d882043b7617bb043d87a9c11ce0aa705c387be5f2ba0bbd4216835b416da176d0b1bbe8f4186dae3d8f11a18f43dda17b10f7d821ec1a4e777b05b69dcec2c6d863da39d830dbf47bea3d0401820342d861e6cf51ec2ef43eea0d830496628f7a47a16f7045fb4c73a47b0b3355ee825f41afa0c930b49826cc2b661f37048782c3c17fefbdd781e834645876094f0ee585f2c2e160a8b0645b60343b42ffdd3ecc8244418fe1f6d054e901b3e07befdd057fa797416fe176d358ab60359fbaffdd84a79f66412220923063f7bf7616dad7dd358a73f776fba087939f09c7b36fbbea0d06b775f778fba0c7f6a868788c1addc7dd86868248db281fbdd85a285d143e8a08c50f6abadb357bba8dd71ee823143daade5d7f4eb39742f7de3ddc56e835b416da176d0fb6adb75f3ba9add7aeead774101ee5dd0b277d7762eee96dcdaeee97742ce21eb772eec3465d3b9a5dde36eba7741a32fadcfceec265c126e0a37572e820dbd3bbd80d0ed0b8774141e173f0b27abb754a3a1e6ef0eeffb7415ee163f472e824fbfdbb9edd528e87addf5b99edde76e8967d5dbb0d116d6e73b7614de0c6f0fdbab9736dbb1db70597a0d732dbb1edf056fab97411bdc6dd8afba797417edfadd8627ab974109ddadd8fdfa057335bb085d060787dfd5cba1e7ec56efb6b5fd3a94dd766e878dc3fee0b3f0bdf8ee84149ed50d052dbcf342cddecdd8fe482ccda9ba15e50ef28797c92bdd4dd8b4ea51b329bb080106c087a6413320d990fcb826dc3b6e09cf0697b1ab351bb0d4967ae859c4132e1db70bbb82bdc181ede5d5fae87db5193a09f6dfaeed735b01abc6d04888267413edcf5dec06876858eba0b450ba287d14118a1ed5765671d7610029d5d06c087a6413320d990fcb826dc139e0d2f059787c043cfa835d7446878641232a89cc1aec2db42eda1e2f4f2e828bb3abbb95d04eb8797c167e173f52ae82db42eda093f4f2e858fb4abbb5cd7bd682674a511f95d8b4eb3a3372bbbc9d048887845e692d8417c20b960573ea086f0f11af9741ada0b6d0bb6a0576177e8e5d0edf6f9776b9a500aef2ec7b551dd99e5d8f9682bb55cbb1f4d472e73977aa1a166ec72ef8a75b01a1da15e2e83444b7221de10add82eec3f761dbb0bdd821ec15f608870f4387d1c3c0e0a4713dda897324bb0c8b1e1dbf51344bb825d0ae29926304bb842d05fcb647378bbcd2d7a2e8797c2d7e0c3f0fb6826757d19f45d8fe4820a5573a08792a4c87845b28215bb05dd87eedbe92f8416c20b4a75e692fe9d6f46876ec2f76087b78c0a2d159122ec9114cf82bec110e1e070564833244f76170943ce87ea410d20aa9386c9f3fc2bd29310c3cec7f242dd20b310554afa74deb2c69cd5cef4e743e6e0c7f06b78248c8535d39dfc20b6105a53af3497eceb960410ddfd9d8f119cc74d7aade1d0fc782a6413c27719474eaea742b760bbb0fdd876ec2f76087b057d8221c3c0e169d78c0820a5d00a0b9f428e87ea410d2ba0d754e78677181a615b05bca44741af1fe9d8fb6a76b37d3b0829043482c543f5216ef0598b14731d3b0aeb0f7585c2c1516095b05558fd6d2e39c69d84ea87af41b2a7d64dd4ec296c15160aab4b8e7aa763f920aa9314c8772c2e1608ab4b8e74a76105e1f6d51b678a763c320919068cb7274149ebc9dc64eb34b3b93bf49d0f2f82f7c131ef349464ec2445b019f49dd44e82ccc19260a930f9b8243c4e421dcb0b85828edb01a16330f119f663513b1fc96c06876855e3a09110f08b6105f0820aa90ee585c2c115677bd5ae687db4157a94c0d78efb6b43e1e0b970b5b82e3dae3b0abd7bf465c77085a1da104f09dc641af215bb061c876ec6a7e0afb0f6299264e1864b1d05aa8eaaba63b08b50aeb833dc2f9e095f0f9f826fd9a3a0d190f6a85e3d049acb6ce68ee3bb596da924d6c06876841a221faf528ec788dbc39c51d8ae291f230a3b0a3d059885924d729d91dc21692c743d8a17311d55828f416aaa5810b249476b223b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x83f6e0182d142e8a1f45046287b5411de0baf55b6835b416da176d0fb685b7c19be1f5f0b9885b443f620afb0b7d87bec3b7617bb043d8239dbf7a094705c38a825f9d1f1038414a10b53d7a09e5056b87b5c16ee1f770ae782f3c1abe0b5f04ef87f7c107e15a96e0182d142e8a1f45046287b5411de0baf55b68363de6da16e5054c9fc7506daf9bd064e876ed1a7208e706b682db42eda2a090b6f885fcdee5dc03cf5e8279415ae0b770ae782f3c1abe0b5f04ef87f7d07fab8bd4f5e8279415ae0b770ae78357c13be1fdf79b6834353ffa0baf0b7287d941b1e1e9f05ceaf60578dacfe905b6a59833ffb1e237ebea7af41b1e08e50f4fa7af413ca0ad705bb8573c1abe09df0fefa2465e7fa0b6d0b4ebb2459122f18174027cff73d7a09e505bb8573c1abe09df0fef954fb07fb9ebd0ae78357c3fbeb1bd79b68343411629ebd04f282b5c3dae0b770ae782f3c1abe0b5f04ef87f7c107edefd58fe82ebc1a22836d064eaf1b363fb9ebd04f282b5c16ee15cf06af8277c3fbe1e2329a977bf73d7a1ed70fbb82f3c16be0d6d05b685db42dbe0cdf40be82ebdc1fa1da1048896e441b1e15bb0edd8791c3d3a9ebd04f282b5c16ee15cf06af8277c3fbeb36d4f5e82b5c16ee15cf06afb951415161eeb0bed820a42e669ebd04f287f94142a0ad705bb8573c1abe09df0fefb8674c2b608ef05bc857142da20c590b82783f786fa1dc37ebea7af41b1e0a990b4e85e75085a9ebd04f282b5c3dae) (ReplayFast.packedGroup 1 0x4f5e8279415ae0b770ae78357c13be1fdf6e0187b5415aaf1036d8182e75d451db03841485ccd085a9ebd0ff282f3c16be))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124)) (b28 : f 28 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [56, 65, 85, 86, 97, 99, 106, 113, 121, 128, 145, 175, 193, 212, 215, 248] := by
    by_contra hno
    have : (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 56 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 175 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h56, h65, h85, h86, h97, h99, h106, h113, h121, h128, h145, h175, h193, h212, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b28 b32 b42 b43 b48 b49 b53 b56 b60 b64 b72 b87 b96 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe03fe86ff417f807fa1dfd837f017f433fa09fc01fdc3df81dfa06fd0d7e057e80bf61cfc0cfd027e823f003f787df03df40efa1b7c0b7d01bec3af81afa057d0cbe04bee017c1e7d073e819f069f60a7c027d0e3e831f011f7c02b83cba0e5d032e0d2e82976025c1c5d062e811702177002e0fce83e740f38373a0b9d80e7076741b3a059c199de099c019d0f4e81a706a74153b0e4e064e812741138013b87c703c740e3a1b1c0b1d80c7074741a3a051c091df8047078741c3a061c1a1d050ec0438383a0c1d020e040ee001c1fed07f681fb06fb410fb05f601f6877b41bd80bdbc13d803da1eed0776037686bb602ec1ced0676813b003b70fb607b681db400f83f7b07de03de86ef41778077be1dbc0dbd02de866f026f436db05b601b6835b40ad832db825b079b41cda066c1a6d829b009b438da0c6c046de086c006d0fd683eb01eb4375b05d601d6876b403781b5b816b066b4135a01ac1ead83ab01ab4355a0aac02adfc3958195a04ad0456005687cb60f2c072d0d9682cb00cb70e960696814b43d781d7a092d804b078b41c5a062c1a2de0a2c022d0e16830b010b4105b00160fe683f340f98379b82f301af4079a1dcc0dcd817306734139a01cc1ecdf0766036686b341598059a1ccd833301334119a00cc1f4dc1e980e9a1b4d05a601a6c3a981a9a054d0ca604a6f00a60f26839343578157a064d869302934049a1c4c0c4dc0898109a004d0fc607c6c0f18371a0b8d01c60ec6fc1b180b1a198d04c600c687a360e8c068d0d4682a300a370e460646812341118011a1f0d83c301c34361a0b0c02bde1cbc1d0d0686814302434021b0f060706818343418141b808307034181a040c080d800307fd41fea07f41bf5f05fa0efa832f40978117a0df5817d067d413ea01f41ef5c1de80dea1af5057a017ac017839ea0cf5027a047af007a0fba81dd436e816ea0375875d035d40aea19740175c3e783cea0e75033a079ec0e7814ea02750e3a063aff023a043a801d43f681f6a1bb582ed00ed43b6a0db405b5c3368136a01b50f5a075a81ad61ab40ab5045a802d07cd783cd01cd4366a0b3403350e9ac1a680a6a0935009a071ae1b3c06350d1a82cf00cf60a3402350e1a830d010d7c1068006a1fd507ea03ea86f561d3c0bd501ea87750375702ea0cea827541a7803ab029e0f6a83b540da835abc15a805aa1cd5066a026a8235600d41f5507aa81d506d5705aa01aa875541aa80aab0caa04aa805543ca81cabf032a0d2a8295404a838aa0c5581150215400aa1f940f95c0f28372a0b9501ca0eca816561994099500ca87a503a5781a506a54152a02941c95064ac0928112a00950f8a078ae1b140b15018a87450345605140915008a878503857c0c28342a0a15010a0e0a8305604140815000a87f903f9703f20df282f9407c83bcb06f2049e8179433c813cbc03c83dca0ee503720d7282b9602e41ce5067281390239700720fb283d940ec836cb05b201b2875941ac80acbf86590259402ca1e640e650332c34c814ca02650e320632e04640865003287e903e940f4b0dd205d280e9402783b4bc1b480b4a19a504d200d283a9606a41aa5055280a907297065202528229401483e4b0792039286c9416481a4be0524092500928789038940c4b0d120512808940848104b800907f141f8a07c41bc582f100f143b8a0dc41e3de05c419c504e2838f007143d8b0762036286b140588398b833101314118a00c41f4583d101d14368a0b440345f8751035140a8a063c094500a2c3c881c8a064505220122e1c440c4502228211001143f0b07c203c286e1417083b0bc1b08330a098500c20f4283a1606841a85054280a10721706420442802143e081e0b03820d82868f43a081a0be0504090500828781038140c0b0d02051e828140408380b808f03014080a0804000587fe03fe40ff21bf80bf9e03f81df906fc817e067e413f300fc0f7c83be40df035f382be00be439f20cf804f9823e003e43ef20f780779ff0dbc05bc80de43af01af20579865e025e43cf20e780679c34f014f202790e1e0e3c830f60c780479043c801e03ee781ee06ee4177203b81db906dcc0b70337209b900dc0f5ce0eb806b90d5c82ae00ae61cb80cb9045c87ce01ce7c3670167203390e9c069c814e6093801390f1c838e018e70d1c051c808e438701873021c041c800e43fb01fb3c0fb037b20bd9021e01ec877660dd805d904ec807607b67076c036c86b6415b005b30e6c066c8136411b001b3f0fac07ac81d6436b016b203598756035640ab219580959c3cb01cb206590d2c052c809661c580c59022c821600167820f07e641f32003c07990dccc173007321d9906cc02cce1998099900cc87a603a6606981a99054c80a607267c193009320899004c0f8c87f760f1807190d8c82c600c670e8c07ee81464123002330f0c070c8186414300433c383018320819000c0ff482fa603e81de906f4817a067a704f400f487ba41dd00dd30d74057480ba439d019d3f813a023a401d21f680f6903b4c0fb837ba1b6905ee01eee0b681ddd06ee875a015a432d304b400b4879a41cd00cd3c34d014d205dd01340e34831a604680869003487ea03ea703d40dd482ea43b500b530cd404d4806a43d501d53e06a81aa9055480aa072a4195302540454802a43e501e5381ca06ca4165203281d29834a014a4125201281e29e0e2806290d14828a008a4385306140214820a400503f9383f201f2437920bc803c98772037240b9219dc01c9f87b201b2435920ac802c90e64c1990099208c9006407a4e07481b4905a480d2075241a9302a404a4805243c901c93c0c9034920a4901240e248312604480849002487e203e2703c40dc482e2407103b1306c402c48662413100313e1e8806890d4482a200a24191302440444802243e101e1381c206c24161203081d09834201424121201081e09e0e0806090d04828200824381300040ff883fc40fe037e38277007c43de201dc0ef181bc07b741dba1af00af1fe06dc1cf10d6e833c013c411e30078056e83dc40ee036e382dc00dc43ae20d7005710cb8c05b802e21e7107380338f0d380e38831c410e000e20fb181ec06ec439ba0cdc0bb1c07603b6204dd046e006ec1b60136201b10f580558f80ac072c43eba0cb004b10458c01603e620f31039807aee1b300b3103ae80cc034c6053009310098878c038c7818c068c414621b5c1c310618c0860106200310fe807e8e07d01bd105e880f4077460dd005d10ce8827400747e1ed00ed1036886b402b4405a30e6806688134411a016bb803407d441ea207501b5105a8c06a03aa20d5102a804a8f0f2807288194434a014a2025187140314408a208501f91c1f2037220b9101c80ec8c1b200b22199104c800c8f87a403a440d221a900a910148c39201922049104480048e1f100f11038886c402c4603101d1106888144024478044078441c2206101a110508c042038220c1102080408e00101fe107f081f806f860be003e10ef0837801787f0cf004f0807843dc01dc206e186b802b8405c21ce00ce1c09c011c200e10fb007b081d861b600b6101b087580358781580658412c201601e610730c0cc034c2035d0e300630e04600861003087e8075760d5c1ba101d0836801687c3340134201a102ae0f5083a8606a01aa1055080a807287065002508228401403e430790039082c8406403a43c1a400a42092100900f10838861a200a21011087080308702100410800843f801f8303e00de082f0407803b83f06e002e086704138003821ec183b001b0435820ac002c1c3980198204c10460006087d060f4007410da082d000d078750035040a82094001410f20c1c800c821a4105200caee02401c41062081100210600401f8107c081e006e07c170007021d8106c002c086606095c098100c087a003a0703400d4082a0405003903064002408220401003e03c1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87a9e8cc30043d920c470b238251c11361e9b05cd82d6c13b6083b0ecd8d182743309f110304a8662ac60bdc990cc7f044e52381911f089062683316fd059e4906653622fe89c0cc7d6c3d361ddb100cc5a2419913fe986998312a5fd31db10b588564468d23d690bdc8226465d20d4f0fbc85a2c2e660ceb0f5185a8c628216430b7782f74145a15c304f74cba6100208d10fcc85bbc2e5e33690475833ac1a66173304998212c3b0216f117d04eda6188e089b04ed4cda63d4629710b514f5a618020b5d066c87a842c720cc90ae78276c11360c47059e85cf474d30bdd1534c770c2d46090504758b1a61a661e8a9a34c200410d60a6b0f35834cc116616b30f15823ac14560ab30b5187604535209ef0406828b42dde1ed516b04a6a63f8615ce98d4c30046c52084114d8876c42d621e2d0b16856442dde09ef1088823ac19d60d330b9987a2c2d16084b14e48cca44e5316bb1d208aca6113617da9994c5ee411321f7906a78be842b9e1d7110e482b2419b209db1f24821e26c533f410f16858b42dde09ef1088823ac1a661e8b1be4490a6199238298f84832a250530d5105a88353c2dde0a8518a04df263e361d9b1fa08226c1736162d0b5d8251c13de2b09043c8a72619b215cf10e4c32143f8609049764c300416b61f5b1a408226c3d361f1b06238776c13762b09066482b2410f215c10f50821025e930c010ee687f3441a23f41067782d6c11360c4715848952674422dc104204a5262cda3fe111f08d9227c93089b06238ac226c93080112c4831043b0209330559834cc2d660bb3054582f2c11d61e6b1bc485a8c4ee22fe09bc4c5f343f9a20d10528833bc69020899042c87de41a9d2589860082d746ae20b5b0fad8226c3d361f1b0623826ec17f608411d8487734179a1fcd04f7833bc2d6a34811584857d410f20a7d1384c58e416793b099e848bf8256130b5d05418320c16793d0984008982457e216a3047582bac1a6608b3049987f2c62221d809304c200410d61e6b069985acc15160bcb0ab5823ac156609750f518760419821ed50eea85d043ef20b4295f8c20044ee20bcb0be587f2c1a6617330459824cc3f661e8b0f5985ecc2d160aeb0ec08cf843d4615d51a788b3c64e220bdc9a78c2d742e7a1ebd0b218290c167a16510afe8ab842f7127718400825d43cea2e710bbe876043baa0bdc9ab8c834450e12571851685bbc52e315cf0521885c63b860bdc9f38c28b463012e71849982acc1a6616b305e5823ac3cd61e750b5187a8c2efa16bd05ee4a1c6100222d1101887db419de2ab10aea8760412660ab3069985acc179608eb0f358e6c67ca216a294d8c28c4726215cf04f78bac63d161fc306998eac611d616a29558c20042f6a097505e585f2c3f960d330b99822cc12661e8b0615821ac3d66168b049582bac3b0216a30f518e4c42d6229310ed84e4c62da237e09498c5644606217b904dd87a6c190e323104f78203449c132318b1187a743f1a15c3049682f7411a2164306a74c0c611322ae09018c300419b20aa10ed88573c3eda0cef1ce8825d417960d330fd987a2c63c139d184008575415aa1d810b77824cc145a0d3304f7823ac3f8616a29168c300410821f1b0ecd8226c173616bb04a38ed4241a31dcd05e685f3413de31810b774ed4610023a510ec0824cc15660d330b5982f2c11d61e6b0b518bf847ca309750f3a827542efa0bdc9d28c200416ba3b11134885ee41132087d059e879f419060cef0aea825d4179617cb0fe5834cc2e6608b30f95821ac3d66168b055582bac1a5a0bdd157087a8c157a0d4104d649a4616ba15fd059e85cf415060cef0aea825d417961fcb1448c34cc1166086b057582f742d4627118ee18573a76230c79043c8226419b222110b5885b444c221f6d06778c4462baa09749088c5a8c3d4615c3052182f724c230bcb069987a2c3c0a15ce9108c56443eda0cef0aea825d42f9617330f5985a2c55c13fe18b818bf863eda0cee9bf0c28c42b9e09ef15f0c7f0c160933e19ef088f86190a15ce9ef0c7d6c3d3609bb043c833642b9e31e18f02824143f8617d09770c573c190a1e049370c2d6c75c3089b0f8d4ab86158216f10b9787e641a9e0a850fbc49386180216bb04dd8226c3d361f1b0fad8210414621db10b58828b42b2216ef16b0c5fb41919356185018240c17b939618ae282eba52c30c010f6485aec137615bb044d87a6c2b361f1b0bed87d6c17b63a411a30c33241592084104f88354440c30ca91fd0c7da42d612fa1844c87e642c8a172e9dd0c5b242e260ced0576879727b4308010f0882444620216851c908760412661f330559834cc116616b30685823ac13e61e6b119089c843f9a08831450c5a8c3d462f210f5e876e25e430bdd0fbe856e24e4316c90b898264c2b2609289190c5b243f3e0cef04944d48616ba087d0bac4e48610021e5504aa82dbc3c3e34011b20834cc17953a2186008808415921ddb05ed87a6c2b361f5b0bfd82ec413820bf49010c30042d821dc105d88b30417e93bc18f6482ec43b621f510618832a25b830c011d60833243bb60bdb0f4d8566c3eb617fb0ed885a843be93ac1860083284134222c18ed8877d459831f5b1a60c7a6c17f524c1860082d6c13b61db10650833227e831f1b0b4d8226c3d360b5b04ed820ec46830cc9056487b2417621db10fd487da4195131418be68350c3d453e418f16828d417e936418fe68220c2ce93a41860087b24137615bb0f4d8566c3eb60bdb066482b2419421f090b5887ea41951378185a8877c415922b8185ae8276c2bb6089b054d8311c10b60b3d049a85f0263030c010f64876c417620a310b188ea0616a21f511940c21041952169b1640c7a6c1075348185ae82d6c3eb6089b0f4d8311c13760c790bdc857f415060b3c9580c20042d9217ef0f4f87b7c4c013501860087b242d221e910b584c406100216c90f478563c109e26018ec0824a43e6632018459827ca440316c906a782b3c12513401840085b24126616f30ec08227c1251) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb13068989e3417ba0b7d04828573a4f1b2dc5055e884342e5d338d9a40831e441a216bb044d87c6c791a1e2d0b77887d4196e15e9104685c5414862a8d856587a8c196616ea9e46c30043b620bb1055082104511b0d51175a8353a411b15e90bb685c543e960ccb0565834cc11660cb3043582fac2dd6250d963c82f72721b23e10ae78240c5419210d847c87e641a9d2e0d90e4878142b8a1e210be84a8367dea0d3305458d58418d6173304398262c149621c90f02827bc2da2162d0ed882d6c6902089b044c8311c43f12df58b8a87d2c4beb0d3304358d58253eb084104a8832a243eb1f6d1dfc4fbd63d16086b05ee825f43afa0904957ac33bc3f9a27b5065b857a416da23e10ae78edd42c060d0305ee821ac6eeb0d3313bac7d2c2e293b758b8a820043e960ccb0565834cc11660cb30499821ac3f9616eb0b5187a8c3b860bdd0b5e825d464eb0a6105b08760278eb1fe506544b1d62d4616eb0b8a832cc1595287596408591a60eb1d6304a28871416252fb58b99877aa6f6b089b05ad49ed63f122a050b368f99419b21703151a8353c150a35351a5a8ae5418823ab50ae74bad62b220b511b328a0a2756b2a6915528ccd41a661643165ac23ac3d4534b58ae78a9a4592a089b05ad897942b2233350b2187a8c766b2759057c4acd62e66168a999acd8d417ba098b0b99831aa6a6b089917ac8590c1a8622650b998262c2b9e36359534887247c2a0bdc951ac30043d9223e11e2a8226410b20c590fcc85cbc71aa1e7d0b1c8573c10821f1b0b4d8226c3d360b5b04ed8221c107625e5046885d44195232d50b6887da43c0a1f490f45875c4627132d58b1187a743b62092d0fc68f8547b8938d584008300416ba16230f4e8f594167a1fc105508311c529215cf044d88a1416b608870b20859143b6216b10fc5823441a66092d0fd987a2c3f1a17d10f024f156782a15910468835442dde2b9513ca82d6c113615cf15348b2524f2b15cf153489652572b0c0105ae857f42c720c79196c821024b2b1623164a8226c2d7608c71b8a831e43b6216d10f028262c2e661683063588ee2592b0b5d062382cf42e7a0bdd06358f8547e2b173304c58a7226e2b16230f4e8221c125a1f8d1f0a82f742daa0a430f51833ac2e6617ed049585a327c2b08010435831ac1a66173305e5821cc13163c789e0acd054582b25e50ae74d05616ba0b5b0bad87d6c11360a9b0f4d85eec188e0a7b04dd831e42bfa0b3d05de879e42bf135e585de82cf24bcb16b105d885b443c0a1e8b04c5834cc2e6608eb063585a8c3d4625710fe1827ba59cb1e9b062d4d3963d920b5b0bad8226c153617db053d832a411ca1ef893b2c312c10d61dc519b2c278c17b923658bf6835727acb0c0105ae8216418b2396584208a596167a31658ecd82e6c128d3e658b8188f8440c936658b77833ac1a8617330b4582be244cb08010bd985a2c48c93465847285fe248cb1f7911a28280414a130658f0e831a240cb15cf17e283104564a0d4f1552834cc17660a8b0475884142d463141141485ee43f8616ef04dd827bc3d360a2d0fad82ec2554b08010499821ac3b023b2505ee8590c3d462f590575856f411661fcb063a8588412e93b2585ec8a9a2564b1ec906a8821642f7216bb0f5d826ec11360a9b0f4d85f6c2f760a7b0fad879e42bf216b10f7c8210c2da208e50f51832a411d616310699827bc3d162be097e2ce51411322ec506a787e64738a172e91e2c5fb416853dc585ee8b7162ac629c49ae2c2f744b8b0d3304354e7163ac629c5858987914438b1deb0b998212a5d8b0801060082d745eb2164306a18d5143ef223450fe08280410823ed905288766c17660b9b06998251c10d60b3d19a2c79f417b9234584008a524148222849aa2c2a2c7d0a168a9ca2c2004180217b90b5d87aec1376089b054d87a6c3e360a5b0bed82cec2f760c470413829ec3eb60c870420879e43f8229b114a485ac43b6215911c428353c450a1e410fbc8bd641516168b0b218fa161a6617330435833ac17ba16a30fbe8a9a2450b08010ec082384690b09330699826ca710b1ec905ae87c4c2c461e9d0ba8823441952092d0f8487684176a174d059e82ba4182a1f150f2987d0c13f12105844c821641a9e36058fbc823e41a860a509502ca3e418061603068182f7410d60c6b069985ccc1516087304c58292c57f227f9843c8efe64e523db895fcc33646bf21fc114e485f445dc135f99edc891e418f208990ae7887e610020b5d0642887243c0a09050be88788c3c4208f906a783164167a0a391cb04a3e610020b5d190c8ad641a9e0a851e5c8f6e418f217b90afe8336448f20b3d0eb688ee410d60c6b069985ccc179608eb04398262c2d4615cf0fe18f1e645321e04963cc5a8c68f30b7d0689491e618021ec906238591c128e089b0f4d82e6c16b609db041d8766c757123b98b9e8d2627b730c010f6485aec137615bb044d87a6c2b361f1b0bed87d6c17b63ab9842083324159216c11d0c4f2e618020b5d044c8bd642c860d431e6c8bf6419b23e39059e879642cb208410b9787c6c113609db0564875c46932086b189cc34cc3f1616449f1cc20043cfa0bdd0ae7821ac18d60d330b9982ecc1516087304c587de43c0a21c90528828042fa12fd9840082d747db20b3d0f3e82f7410d60d3305d982a2c3ef20a510500829043cda26089f6cc300416ba1e59043e8210410f232d98f8d8226c2d753cd986008311c128e089b05cd8276c3b360ac90ae0821025eb308f90f5189d662d16173306754ad6618020b5d14b088f847a322799042c8316410820b3d0f8d879f4113609db0564875c43ada2fa10fc58212c1a6617330435833ac3bd60bdd102cc7a8c7f330abd05894be6618960d330fc549e6610020b5d063c85ee419b215fd059e85cf43cda34990435831ac1a66173305e5821cc131615cf0f0288724453317d10690820843ce9349985ee8a9a42b9d389986258a2661a6615ea984cc7b241aa209f10b58857e43ed20ca90f3c830ec2b36) (ReplayFast.packedGroup 6 0x21109e19c30043d920b5d04ed8576c3bb6089b054d87a6c3e3617db06238216c3eb60841059e8a23410fa1fbd0be089b4c13e20d4f0654856147f412ed386008ea043d9126d3860082d743e360c47042082cf43c6a1df10ae085cbc75da22029869c7f0466a60bcd04f7828c42d6a399315c98573a66a729b1040082d745b2615850ae78353c57260cc91cc98276c3bb616b50eba8226c3d3609ef062387d6c3f860b3d0f5885a8c2e7a159104758d5143ef20d33054c824cc3b012b93850482a24175e3d93856c8e04a5b273e930eba85a2473270cc90ed08276c11360a5a9f49c300416ba24c10ed88226c3eb60c470f4d82cf43bb60bfb0fde83324134209f49849c7b243b0a2ec917a48ac24188e1647123c8226c3d3609db1260820ec47c20cc90f168a6c43e1216ef0b588b04c1951261395718884c3d1e1d8513fc4884e2d0a24129e09c7b6454d12c138ac885d4464b924139df188062702708010ae28312c14960d330b998342c166635bc9df1c2d7413b60bdb044d8566c14b60c470bfd82cf47c8216ef0be687c0c5362168904da8768275c70ad90ae74ab8e18020b5d14118efe448f20879059e87a3c2e7a168511518210418823a210f1a877343c5a162d0b77827bc3e062c3d144688e8c175e2cdd04ed8576c3bb6089b054d87a6c1ab6167b05bd8216c3eb616b10f448be8c1a9e0d4317ac8226475d92fa386ac85f043be209310fc287f94104923a384008fa8c2b8a27650699826cc1a1615b90610833827d4708010aec8276417ba1d810f358ca8e2d660ab29151c20043d921f1b0b4d8fd0411361e9b0ee6878b42c5a09db041d85bbc13de0cc90564828243ae22cdd05d787c0c587a15c50aec8276417ba086b0f35832241a6616b3065487e2c156615f10ec085cbc3d3216449411c22142b0a1d850ae78353c3d1e28430f6c85b646e860801060082c0c7dea0cb905ee834cc18d61e6b054585ccc2d661f79047c8262c1566159106a18788c3b0216ef0582831043c5a16d1042089b843d613743860082d745c860c41042087c6c3b36089b05cd857ec128e0b3d1f2085bbc2f9a31bc9721c20043b0209330559834cc2d6609b30685879ac19c20bdd0b4c876e250870c0105ae8e60c13b60bdb044d8566c3e360c470bfd82104167a1e351f208ebf417e93983866482824750615c5166e82eba5d0708891b41c57c43be232809d41c200418960a4b0b25834cc2e6608b30685831ac18e6158b10e487814120a17d104108770c2b723303858182f7246070c010f6483364780628fd0ec282ce419760abb044d82a6c13b60c9b0fed8332478fa0ac89101c25b473893c03860082d743d4215a106648276c17b6089b0acd832ec188e17fb059e8a3f4110a15850ec28573c1a720d4f0f478dbf418061fbd04fa8773448f936fd9f20877d475fb16ef0ee6858b41a8609ef10e487f0c3d163c3d05514a3f672da1e8f0b4287c0c46f92f7d8f64833241592088904f8832a266fb09db066448df6733a0cb7135e82d6c3eb6089b0f4d87c6c2fb61ddb1b3e4b9f6566a0b0a9b3ec7db418021ec9066482b243d423c7d8420827c468fb0c890654491f610020b5d0fe0878e4167a15cf0b9e8a9a417ba086b0f35834cc2d660d0b05598d6f62b72341d0f5c4e6f63b8a389906894c6f61a86314117ac823ac2d3235c4935ec200418020b5d10688bc74473a225d0adc87ae43c82203d0f3e85f743ffa3a3d05d88f2343e36089b04fd857ec2bea09c1069a8c60411a209ef06a785a6417ba15cf06358973443913a3d8b16827bc2b9e2eb110e44f0f61a6608ea961ec312c14960d330b99823ac18d62110901ec200454ba1e2d0b1685bbc13de2e1d04108588449ba0d4f06008db7410820d51160a4c7763ae21df10b978bb7612da30749b6ec7c6c1936089b054d8276c15761739166ec7a243eda0cc8926ecc50477da0c990b4c823ac19d616eb069985ccc19660b2b0f95821ac2ae60aab056582f743de217150ae182d34129a0b9d0ace8243474bb0d2d0b564a97647da3c8c992ecefb41a9d225d868585c2c1a6608b3043582bac2d461ea3138882f74148616430b778353c573b1e2d19cec23441761239d85ae857f4713a3c9d043e82cf2733b08010af485c543e960ccb0699822cc1266170b0adc8ca7618c21d610ec04f27616ba389d059e82ef467d9389d84a3891e417360af50ecd8f2325e3b0c010fe082a843b621e2d0b1685bbc13de2e1d0f5c8342c2e160d330459821ac15d62110970ec2004483a21110435879ac1a6616b3068582acc6fd9341d8f2087602483b0801047582bac1a6608b3049985c2c6fdb1d810f20856e277db0d431d9a8c50267db25ed11f6c326c15360abb059c4d7b63d120cc892f6c3004791a08410f1682bd42dde38ed044d832ec16713aed975a832642e5e1df1056485f042bb60a9b042d4e3b613b60c7b066482b2461321df106a785cbc1a860c9917ac4cdb616ba1623059e87a0c188e089b04634e5b6721a3fad05dc8ac2469020947106882e6c3b3623e11e46878b42c5a0af50b77827bc5c5a27cd1046891e4196d3fad91f088eb25f5b0d330ad54deb61a660cb3043585bac422133ad9ff487d2a475b0c0119c6822647c9a0cb71ba688344645a173d1196858e42b9e25e50f60821043e36169b044d87a6c13b6083b10568353c2c862f589056c7b243f3217510b97832a45b8a166d064483322465b0b5d059e8251c17361d9b1e46878b42c5a16ef04f78b8b614861ea30475834cc3d1629c89916c8b342e5e39cd13e68f5941a9e2f5906a185bbc3c5a3c8d1fa08df362cda39c493e6ca6c42b9e1db11534858b417ba09ef1f8a831aa4b9b173304c54e73610021e7d051c82f742b9e0baf063585ccc10e6098b05258b832459b0b5d0fcc859641a9e2f5906a185bbc7c721e2d059e8c5947919374d860082d7416b62ec9044d859b43e360c471ce285cbc729b1659052c8c536167a163904204f9362bd2176d0b8a87d2c11960ccb069985ccc11661e8b043585a2c17d6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01050882f8410812067840e85ea27f4f0bab0bd5822cc1966170b0b758a282674f1ebd05ee48e9e2ada3da7840e835725b4f1e9d05c68a9cc123939a78ff68a69e3e3a0b9298d3c30042d9217130488834443bc20c110fdb8293c108215e90f8d8326c11360a9b045d831ec140e0b071a6385b3c538e2ac7066f88b1c5da60a6912138e3cc10d60a6b0699822cc3e9608eb04f98286c125209650b8a878bc3f861de505518250c172524279013834cc11d6250b0f174809e1002093304358206c77e60aeb045985c2c3b7215b9054c85a643b021dd905ee4a71e2b5617ab0699832cc10d6081b0b758eb1e71e63bf29563cf2ac196222c785c682fb4598f156d06ae4d31e11a215850afc877e42eca1f589063c30043d921dcd05e685f343f9a082d066f8757c18be24db16258d11c2d9e08d10ac28d12c3bc20c111e45821042b621f1b0b188226c19520c7b15394d11e12f22e8705d0824441a221fb70527857a47b0e36cb1c79821ac1a66177318c34f61e49560a990edc87c2c19660cf318c3c55b411e209489f43c2fb42cb92e8784008d12c192a09950eca876143c5e0a4f1c8383454441616f304f9834cc11660d0b0545829ac71e62d5b054c87ae43b721ed9052082f742c8616f89c83c30046c763c8b1cbd8c16c18820a99042087c6c1936089b054d8276c1176157b050382c1c2eb23bfb0f5882734153a2ed29bfdc24a416e209489dfdc7b24156216310ec682e3419520cd50554821a475f61eb90edc82b643ac2096f166e87eda75f716c9068582c2c2e160d330b99822cc2de61e8b04358206c12d60ccb04948b2ac2bca1ed90b8a82f7414ca16430ede826bc4af70c6305624e5ee180216c90f648348c2e4636cb1c79832fc117e0c41054c821ac18d60a6b0fff821041a661733045985ffc3e360a8b0fa58262c13e60a2b0eff8226c101a09ff045d82cfc2dfe1759067f828fc3efe177f0ebf825fc3cfe0a7f043f85efc3b7e15bf04df87afc72761eb10b68858c45c960ca9055c82aa4107e0929055f857942d7e17150582855e4187d393b8b64856445da616f90534825941251363b8f6487f04146216b50f668341c3e0e089b0acd82d6c3e761eb10fa8832a414d21f030b648d7ac15322cdb0fdb875843b720d0b0b8587c2c1a6608b30659875cc2de60ccb0679824a412ca0b710b8a831242dca1708966dc7c24153a0ae8926dc30042fb61fdb041d8226c15361e9b050382c1c2d363f0b19adc210414623d5b8b5a87b325ab708010f74827a43c2a220b158085bcc3de609f30b6c834cc2e6608b306858262c14d615b90f5c820842d3221710b824c16e10021ec90b898e5ac6bd63c8b1ff585b4415621631065482aa461361d811580824cc16661f330af2834cc2e6608b30fa5823ac13160a1b0b8a85594172617c30651875e41609309b8b6485c4c2db20c610fdb8b86c3d7221f30685834cc2de61e8b040d824a45c9615e50be185c542aca0b92970dc300411320c9904d7857c46036089b0f8d821042c6a1d8d0be08b3943c0d301b8abd85f1c56e53feb860087ac416a22ed304208326c15360b07054e827325bd7161d05c94d7ae100216c90f6485c4c3f820a310b5a876043d9a09330f998341c1a6608b3044d82a2c3e9608eb04f98286c16b61eb10ac887d4419520a690494825942e2a1de505c98250c19460805057c4e5ae10020c010f6485c4c42561d810fe085b64791615b9068582c2c1a6617330b7987a2c10d6081b0bd985a2c12d62eab042082d443d6216311725832a4124627f30be182aa417ba0b93052885a642aca16f89755c7c6c1936089b054d8281c160e2cab1e55c32d43d992cab8b8982ac47b9524ab860082e841a221de106088293c10821f1b064d85a6c11360a9b0f4d8281c160e083b0f178200458561d811095c24cc15660d330b598342c3cd61db90adc85a643db20bdc9615c5c4c2db215b9068582c2c1a6617330b7987a2c10d6081b04b5832d43d9a0cb11ee5cb92c3b1a092313f985f0c19aa0bdd05c985a6416c61dbc9b65c200418020d231b858d12c1a221de106088293c108238f3064d85a6c18d60a6b0f3582a6c3d361733045985acc160e083b04c5827cc15661d81065a87b343c5e16d91725c5b243d9216d10b1885c14195215e50554824a25897338b0f644d12e3d923d8b051885ad43d9a0d0705838226c15360b5b0fed8c604671717e9040c832a27b170c010f648f22c630217e9040c8bb4c195217db041d8226c3d360a070b4d876344517163504204f22e18020b5b0bad8226c15361f1b0b03821047e17163505a8876326e171d850f818293a76170c011fa08e8841081230b85fc826542bf12d0b842c831e26a171d8505274942e3d4616a30b218250c7c15210b8ff68334a7c1717130ee185f0c4c170bdd05c9829ac641708b3050d4882e2d921ee904f4824a2681716f304f9877cc1a6608b30b598ffce11d60a6b0b0d8efca4fe71dc30f174efce2e261ea30b518590c12862df385ee8270c172525f385328326443e6171498f9c7f0c2e0921f38fa58332c1a6608b3043585c2c71e61eb89979c2c4c45e7297305754f3ce1a661f4a9679c78cc14a934f392e287d2a49e7171d04944e3ce3c0633029479c5ccc125530f38ad5876ac1a6617330615824ac101a0a8c95b9c338c1589337397d6821aa46e7096d06ae4f5ce2b5637ad0bd54d5ce3eca0c6892b9c2eac1a262973845982faa62e716eb10b9c32cc2f553e7385f58b9ce11660baa9b39c34b4155926738f5c828843b712a738472877e264e71d85063c489ce1a661e8b0b824b1ce17ea3473844d857ea48e70c010f64826bc5d06096e9039c5b242e261e290f52826942b4a1da504b38759c18ae1657067b85bdc16de176f0bf78207c183e1dc9041488c0c4c260c03184987a3c2d0a2cb398698300416ba253306648276c2bb6089b054d87c6c188e085b042082cf4511a087d0fde8c7742f81253385048f0cc6bda0baf0ae782b64750615c49b19c24cc15660d330b59823ac3cd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4d0494827cc3be608b30b59829ac2c360bdd05c9832f4183a088c93dfc5b242e262ebf058e85c74125216f30ef9834cc2d6608eb0b0d886fe15461e4305c94bafe3cba1f0d058682a8c1a9a2e5f047548afe10360a1b0699822cc14e61f3315bb87cc2617f1565047c482fe2d920929141f87594467e0d5c9d9fc207412512b3f86218ccfe16c60cd2919fc788c14260cd2969fc20042d921ed10ae88b19a527f171305e1829341726161d0f2e4d8fe2e2616a30f518570c17862a8e911fc7b243fd21fa905644d0fe2d920d5d1c1fc26a41291283f8b6485c4c2de6081b16f5824a26fbf246714678564441be1d9510ef87edc2bd208d11a2585b3c19be3d171c774877e194a0a4f0f818cb7c776d26df8b11857ec118e2c76996fc882c2de609f30ef9823441a6608b30b598ffcc2d9d20df9d7787edc62be220b0b79827cc3be608d10699822cc2d6616cf0475829ac2c36211698afcf95c3eda265f1eb74b97e1a660b2a9b2fcd1f41991265f860c82d443ea2201f17cf8226c13b60cc9142f832245da5285f86008930413421d851f4f4be7e18021ec90f8d85f6c10820ca9061887c2419921ddb0f4d87d6c3b621d8516f78fa7e149e1e2f0efa8300c4a1608eb067582bac2dd60d330b99822cc196616f30ec58312c2d16170b05658f07c113609db0564833241412211f064c829943d721f790ffc85c52423f0b851d0f891cc2dca261f856c85712743f1fc10544825bc2dca3d929e0fc5b243d9217db0654829a41252081d141b4807e18021ec90afd85fec1136159b0f8d85f6c17b6242904204b7be565e0c009af7c24cc3e660ab30699822cc2d6608eb050d879ac77e526ef8acd82f6a75df15e915b78f5bc7a2e2cee9e77c34cc4edd2cef96258936c19be38ef8ab68fb3a51df344b066f4c3be14e61e730699832cc2f56276f8ab688e9c5add2b6f93578dabc6ade3d6f846885b3a5adf2c6f06ae4d5be2d921f511b97891bc149e29c71c7988e9c10d60a6b0699822cc2ee609f313cb824a258df1fed1a37cc23c12b9246f98378293c3ea2372e9837c5c4c404e0d33068587d2c11d61db90adc87a8c2d461ebd0fbe8250c16f20bdd0b8a829ac2fa637b69f57c57ec75c208409b57c55b47aed26af846887d442d9e372f05278e33c12661f330559834cc116616b304758286c3cd63ac69b97c761468963e2f066f4acbe3e3609b5042048cbe180215fb05fd8226c3d361f1b0bed87d6c778208409f17c30042d921ec90ab68fb3c2b561dab0bd5834cc2e660cb30b79821ac103617f30b758efcc180629cf0494829a419522ed30bed8226c16b616bb0ed882a8410f129cf840e82594439f1f710bd44fb3e2d92171311d38357412ba1fed1967c5c74163a3ccf849482e4c3be616b30b0d4e33e653a08009467c2004596e3b37113b88a3c3f2a3d4f0fdb855b47aee1d85143b4f53e4a9e350a96a7c24a46a9f320105354953e180216c90ac285b3c3c5e29c713878281c2c0e089b054d87c6c2fb6175b0aed87ac42da21f031285823ac1a6616f3061582cac3fea398f04948b23c10820a31066f87f0c2e3a0d4c9cc7c7b241552081d0654835743ed2166d066449a3e3b8617c31547c2f7418860b929147cffdc4a1e1fb69647c7b2414d20ca904f887db41591308f8b6485c4c2de6081b1b87ca69c1251270f8ec682e342c6a0bed1a9b48c3e10021fa104b0876026a1f382904204943e18020d31060c82ec42eb63c8b054d87f0417020a7b0b0387e1c171a2da705f685b3c6a6e29c705d587b84116615b29ffbc20042d921e9d0ab68f5dc5eee15ab069985bcc71ee0bb10bad8f22c15361fc1053d8581c3f0e1d8105c68b69c3ac20bed048e85b3c149e0aa91f0b824a271ef36e7162582e342fb6089b05034bdde458e307705038aca458952b778400879842f421d809ebbc5b242e2609330f99834cc116615ab04f98286c474e0d5d04ae8e9de734e0928953bc2fa43fd20ca8913bc7654172a3476963bc7a0c17e934779ddb87edc7cae3076943bcca74149d307791638581c1536175b05d84dede11660a1b05c94eede2e260ca504528293c135e096d0f818758c162615eb05f5834cc1166081b05d582bac1aba095d0b5188ade3fda3cb785e982e4a596f220b0b79827cc3be60d33045985acc11d615eb05358586c68ad3b37987387634171a163505f68855c526d3537916383574546e1fb6949bc9f5c3f6e2e3706528bc5a5c6f2c371beb8f0dc1aba2a378b36880dc113628369e1bc9c5c6a152c378fba880dc11363e57141bc79741a3a38d6901bc7b243d3a09db1e6b4df5e63ae2f1693ebc5b24458e156d0ad582eac1a6608b30b79823cc73af092914ebc7dc4129131d79f2b87b243d3a0d5d0f2e859b41a3a3b571c6b8226c79af1787048e87fa410d20ac89c6bc30043e360a8704c382104165a168904da85eb276af0c0104ed82f6c1136159b0f8d856ec2ff60841043c856843be9215792cb8f95e2b560bab0bd5834cc11660cb304358206c17d616eb1a2bc5c4c12da35610f5185a8c40af0b1306898354c13a60b9293cbc20042ada09490f24823c42c121d8096cbc29ec15361eba92cbc3004458e0d5d0f2e87edc2cda0d1d0b8e8d79c19be1575056682c1c2e0e0a9b0f4d8326c2d0e1d87042082cb42d1217ac978bc293c46e627178ad5834cc10d638f31fd348c5e116608f29e8bc56ac2f560d330659821ac103616eb108bcd58477e53e178ec28d12c17620cdf0fad85c743d361e5d04dd856ac2f560d33065987a2c10d6081b0b758efcc18063ce7043c825bc19b21ee50f178774463e535e78f2e834742e3a0cdf065a82b343bea347306834db9e3d3a08191625824742fb6089b0bc34f39e3eb63c8b0f4d830e471cf09bb043c4a39e5b823b0a9873c281c2c0e089b054d85f6c2eb62c4b05d8856143b0a1e2f0b678293c3e06250b0475834cc404d21678f24825a412b92e678b1a8296417e217c09d33c300418f20879052c830e410812c678494876443b01246785d08c69a70cf) (ReplayFast.packedGroup 6 0x52518b89821ac14d60d330459823ac14365c10ba28de7042e255451ac2885c4ac8a30a990f4c82d92f0a30a650b8a561462b5617ab0699832cc103616eb2e085014618322af4bfc8c78442c9d5f9184ec85b642fc94f91abc89f444e7c1579186818f5cce7c14791840085c4cf52215810b5385c5c19ee0a0f058782404e7c215ab0ed585eac1a661733065987cac1036157305558246c2dd60aa305e182e4c2cc6096d0669875943cca1ef1069687ab2f52352913a0856a46194a1f030ac752a46194e0ca50ed354a462e2664910ad18768c46e60bab045982fac12da0912b248c240cb1227d1111b95624610021e550bb38255c16de089f2c08878ac12560d330b99876ac19d61e5d06ae82a8c163a0a1329d052c463d361f5ab988c345c16220a96b188c7fec17361dbabe88c56ac2f560d330659821ac2dd66c10b288c5c4c11d60ceb069985ccc1036091b066982e4ac22376110446824ac2e661dab1dd095382ec2317130bfa93e04e9c20d330ed585eac1036173306598246c2dd60cd32e08d4b8415456c1185ee8570c154574118f5185bac196617ab11b95e046106e2720ac08c20043caa0d5504465c0462d9217130f52826942e297fe18bb18799412896fe1840085b243e220a91054659f8616ba0c4705a382cf43d6a0802a5f0c2114198973e184b698782a7c31ebb054d875ea87c31fd50acc876f2bbc316f334f0937862e2616f30ef9834cc2d6608eb0b0d9cb82d3c30d330f218b2d2e3c30b6305ee547863b321dbcb0f0c2574163a4440bf70c5c4cadc20b9310889db86787a081aab70c5c4c10d60a6b0699822cc11d60a1b3970c5a8ca5c30bc305c958b8610021db90f5c82884d9c317610ec053386719e1db8ba70d1c04a9c3676105e185c4c6ac20a6b04598286c17260c1d30c0583862ef61e24a070c58cc3ca57f61868882fdabec3089b05438261cbf817761863c8b65c3df16761b6d08d5828ec308010b6485c4c178615c30f11929842b561dab0bd5834cc2e660cb3049985bcc3fe6086b040d824ac12361e730b7582f74172638ff060e82e445a7e1f912e60876043e6209291d3f8285418421768a530c5c4cc0c20bdd065e822f4a7420d330539878ac11d66a21060e82874d1020b930ae885cc4457e0b911dbf5818610d60c6b0535834cc2e6608b304058772c2e5609f3050d97c84e8424220a5d0c2a6c2e760ae8a9d0c5c4c1036400105c9830749c016da18435831ac14d60d330b99822cc11d6080b0ee585cac13e60a1b0551820042e261e4305c982c7463fe1e5d3780855f4ce417aa186a882102b543432115ce5aa862b5648a106ae5ca866d5e38cf138b58a8618020b5d1f2082fd43bea0b3d0b1a856d4108164a1844d8261a894308c3062c831e45b2e09f8a450c5c4c2ad608eb055187cf4d6417f218f5a82cf2be4316c90ae88a4fc1251772186a685934ce430d210f9a51c861a06160305ee56c8615361606b590c5d4c16854b21858e825741aba171d141f50c863eb66e21382087a6c2c7238e6ba90c2d742fb6083b35608226c3d3616bb0b23831e410f20c5913845048616ba08c3043e857e2dc430b5d05ad87d6c11361e9b0623826ec8f820b3cb510d3e041546088d0ae1832f417b942218b8987974183a0b9305e18c7fae8430a730f15856ac2e621f9113df8570c3c463a7eb810dbf041001502184ae82c742e3a5bc0bfe0cf9cc12b95fc1859685eb2df831fc306828253415fa1f210f9a51f0618b20c78bde0cfe6416855bc1847591d041a66283eb9e0c5bcc13e61df30699822cc2d6608eb05358586c6ac2363eb2e0cd584162545c18ff683572f3830b1d05c9567062f861de50582527063d9208d10ba88557c3dde0ca8bf60c237c2bde1e5f0bcf9db0658962b9cab60c78b4176166c185cf8217c15de5ac196258f9c2d5830c010bed820ec11361e9b0b5d85a6c95015cc1862198e043d454cc18f74827a42bd234010699826cc179608e1053a523062e2608eb23a0834cc183a081b05c957d064416095cb7a0c208c1726176b2ba0c5ccc183567418bc2859128e8308eb0b75834cc196616f30bd58882c1ab96341860e8790c1aba317304515b5063d921f130b1682ec42b2a1ef90432879e2b2830b1d0419823f416997141858a8882ca88216a2a0a0c77342f9a09b10ed8823443dde2c4aab20c34cc2ee56641840085b2415221ee7065385fb42bd2658106ae589062d9217130f52856943b4a1dc91c868feb2a8833c3d0b79591065f5a095ca220c25741aba171d34405a1062ea20ca8a420c7b4c3ca57041860082d6c3eb6089b0f4d87c6c13764a80a7c0c56ac11d61e5d062682a8a8f031713055182f0c2b860b93344082f74c70308bd066950e062e26088b0f458206c14f20b930be182412cb0315ab0ed5834cc2e66086b049582f7414860a8cb0c0cd58410d60d330ad588dcadd030a8704c382cb41759568185468a3cc3b5546819ab085db4b503086b17d68357295032d0b04205ca0610821e59059e58a061a2208d6a140c34443c2209b6ae40c3294164a08b6a640c5c4c2b5617ab0699832cc103616eb10df5a2062d921713060e82874799d60818494827cc11660a6b1ab05bc062d920a1d0686824a43ad2164ca380c580c1a060bdd0435831ac14d60d330b99822cc2b5608eb0b958286c8a020bc30f119f0028a03171305518790c17260b1d0f2e8343412ba1fb50b265f8062ea60b92af00c317c3c5a37dea700c5c4c3cba171d062682a343c560d2b0699832cc2de6081b068d882fc17257c018b898340c17ba086b0535834cc11661e2b050d82e4c183a0d5d043a87974189a088ca000c5b242e2616f3040d82e4c183a1e5d0b8e831341252088d0ad4834ac19a60cb3068d4c7fe100216c9058e825743cba0b4d0fda828742afa092905f285da42e421f34927fc21843b0138ff8b898570c17861e2305ee82e4c197a0c1d0b464edfe1002171304d9829cc3c561f310b708588474fe1e5d060e82c3417261e4d060d85ccc2e553a7f8b6485c4c2e3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd59046188c2a975315eb05895cea65dba0b96a9d4cf69c125163a98516823442b617da986998342c2b716da98699824cc461d75a98f5e8310c3b7241c906998342ab35308010b8985d4cdd5216190587876e417265ac906855baa62e2672a90adc8342c3e160d3306598206c2fd6402905c95caa6100216c90b8987df4180a63290edc8342c16160d330b9985bcc3c16088b061582cac16d6081b0b45875ac10460b930fae9aca44e421ee505b4855a410721f212a145aca62d920a1d0ed492b24168563298b6485c4c3d7a70290ad18768cb45261291d9f820042de609f30699822cc2ad61f332314584a610021ee5041c8782c12160d330b99855ac166646298ec082a6447895a29840085b243e420921221482da494920d33061582cac16d608232a14c79341a1a1ff4a214c5b24bf220b4b0b9987bcc767d7029930585c4aa0531e493d5882572805315a30ed18784abf931e2d048893f2615920bb12be4d2c443bb567c9840085b243f62087106248345a97930cc917be94f2615120840b1e4c2da4113943c98400823ac15d60d330459821ac2e160bdd0b0c876e2f39309d9068485f12d3931713066582bac2e2a1f530f51507262e26086b040d82e4ce02242d1066587af41166170b0edc56b261a66081ab564c24443c3d4ac98edc87de42e16167904598201415d616a2b664c7e142c494cc9864c829943c8954c985b482572c993475104d6513263dca0bc4bc64c30043d920c470b238251c11361e9b05cd8276c10761d9b0564833241912168931a4832a2f6931f090f1882ba2d6933da7139052d26180236830f6454d26146a0b3cb1a4c27c4108143498b7987bcc1a6617330ad587aac113a095cb2a4c5bc41a8945498b6c87602f29308230b8a85b64d49149498699824cae29309650b8a54526fea20d5cb0a4c5984d9c141498400833042f315e498400856e43c821eb8bb24c20043b0217992c24519263b8a0bc504ec82c22d49364510ec0529262bd61e12b924c5ccc19661d6b0b7582d0c3d455c49854c87602d893176d3fe08244ae893089b0bdd5512616421d80b224c5ccc3ee544498ac482102f0931da10420561264ce60800b424d46c42dd21ee904f4857a43bd21e15068a9a6243d4608eb069985bccb7120a173c0856e2610026389054085a04102e5108b1c4db6242e2e0cf705078882adb1308013cc48255c16de0d0104408d002f31359090bf794422d3136189067b82dbc103e5670b0c4c20042e2640890b0c824642d4e1717050782c3c1202220b0b79877cc1a6616b305d982a2c3c5615ab04758786c2c3608f905518314417860b9334408334c151a168d062685cb414b94089840098c242ece0957044f8267c1a0208811a00834cc3c5608eb2c0882a8c17866880b184d7424102e0a17288457426b2120837139085bcc1a6608eb055187f0c125d5909a88485f5c3dbe4070b884c34cc2de55109b7048585c186e0c1f0eef901c2dc1308010b6485c4c94e21e290b52856943b4a09670eb38315c2cae16f70bb7877bc15260cb72b3887a8c587a36330475833ac15d60d330b99822cc10d617b30b458212c1256096b0b8587f2c17d645f1065285c94114a1e8f05d785cbcc9e263f1b6f887a643b7216410b225b7c610021d8111d18276413321eb8a2f8c2004c5e217b5048887db4d9e220731849879f43d1e0bdd18de8258c16261e1321f087e743b020c51393885a34144215bd0f5c58bc619de64f10f478784492e16cf1b8b899dc419de69713278c2004c5c27f710ec085984166a15b91b20877642daa0bdcbfb8c20042ec21ed505a0825d43f3a168cb3b8c20042f6a20733ab8879f43d1e0bdd18de85fb417aa168d062882d0414821db8bab8c76145d923bf918d48c9cc18822104b4b8c7a3c92e31d85157a5c5c610020ba10488833bc3ada1e7504ba82cd43daa1d80ab38cd58410d60d3304758a6a415456a71844d9754294e3096d3c385c9c63b7215b9067e82f742d3215bd37185b1c615920cc90ef8951c62d120840b238c21ac1a661e1abc38dcec42d921713067682bb43dda7b31052e501c62d9209290b79827cc3be65de10699822cc2d6608eb0f0d829ac2c364780b9d8c5fb4eb621ea31eb982974163a7ee10b3199442eb6335610435949441a661e1b2a58566c615561eacb4d8c7f8413c20840b8d8c2b542d5951b1840085b24eca254d12d5887ec410e217ed0ab699ac62c9246b186ae9eac65ce608f2ad58c5b24a16215c90ee482f24143a73e10ed5951442e661d65048d952c62cc60cd2b258c2b84129144b1840885784108158b18bb885912d1630c01060887784108150b1af9882dbc113e6ad135a857cc62d9217133198833b43dda0a0f1dd09ecc67ae61dab3e8885ccc197a092b044658cc62e264e310b53833dc3dba73e10ad582eaca8a20d3304598224c2de60c4b0f7582facbda2176d0b31978c62bc60912b718c31442d194e318b6485c4cb8621ea504d28259c2e2a5cd10565834cc1966086b0b758d5843d455c31840085b242e266dd127c89cf842b561dab05d59f4447ae65451069985ccc11660cbd045e82c0c11260c1d049985bcc2f66092b047998444990209290b46855948ec20c51052089e5adba308010b6487c44152251d135a8517462e260b2b040d82e4c17860b1d06a654746fa2254510bae83074cb015ed1840085b243c320d19067b8283c12521ee50f0485712d5a31dab2a2885ccc183a092b2c0850b46e02238f31546573463e9615ab38088ee84e7c154d18b898568c3b4609930ac98285c106e4550b868c2db42fda6b51056a9fd463b56475105565bd462ada1f7111d387ab43b5647518b9982aaaf6a338cf13cb56d462fb60ca8b5a8c5fb4598d4b518f729cd463c120bc4a9a8c2a6c2b36177b04bd93542baa3167b05bd935463f0a0c24baa8c30042c2217e10420515462d92176d0489857ac17d60d33045985bcc1756095d06ae85c74143a0928bb28c5fb48f2156518f8d85a6c8ca3089b0f4d8276c10762cdd3928ca9dc3d91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dab0bd587eacd6720d330b99832cc2d660ba106a587cac16d6081b141f85a2c12361e730b65834b417267a590eb2879dc2e2a0985228287a8c1aa66f50a282c300c3c460cd33d3c8318c3cc61fc305bb85f943e4a1f990b62831e42d761ebb044d82a6c2cf61d7b042298b62940b16c906ae82574ff721da9141f8306c1a661733053987aac2e620a4d044e5e0162d9216a305518300ccff20d5d0ed482ea42c3a0a1d141f93fa41a660a8b0fbc59fe62e2615ab0ed582eac3f566b39069985ccc116616b305d087bac1036168b0425823cc17d616cb05c99e9643aca0d530f3b85c543c8a091304c282ddc2bc609c50f9287e642eca16c50b24831e43ae216bb0f5d8226c1536167b0ebd82114e6316cf98b898224c2ada16c90b89955e4b6f20d5d04ae876a43fa60bd3058e85c543e960acb0699832cc3f661e8b0f398241410621730adbcc76ac2f561fab0b99832cc2d6617f30b45875ac2dd616cb3d2c979e2aaf316c9050a82ea43d520d5d3358856ac1a661d73062585c243dc61dc4af3cc5c4c2e2a17d3055182d0c3f220a1d10e75e9e63c4608230669858142dca1e630b9887ddc16ee1591059287e642eca0c793bb085aece8921e78ac3cd21e4474d6879bb908200290f315ab33dc834cc12662b76a03cc5e1412897fb98b898357412ba161d1e5b5dee62e260bd3044e59ee6100216c90ad582eac2f560d330459832cc126608f30f39822c4f1721d910b54876043c420c48a2dcd82e42d920d5d1a1f876a411e608b10459859ca837316c90b8982524687e09a90f5482f34b47166b984008792412921e21218c5aae62e260b1d052682e4c3ea60aa2a15cc7cf415457cb9bc5c87924462e1672a65cc2444e9734281069b552e6dfb21f03285c512e6103a165cbc5cc20b43e6158b98fb8855b4129148b98b6485e74707d50b9ba9c910e2c17315ab0bd5834cc196609330f3995ce2ee731753184755ce62d921f31045896a643b5246b0b59cc5b24175617ab0459832cc11e61e73045885aa412914d39840e9bd42ea7365390b818297aca7379390b8182b9af27348390b81833bc3c3e1f9f0fab85db46ac27e398435829ac3cd60d33045985acc2ee609f305599f462b4737fd90b2e5a8e68e42086b05359c5641a6608b30ad5827cc14360d5d3a1cc5b242e2623a71d3b510e6b072170305c7560e62e064280b41cc7844196d48398b81877dae073089f0fcf8ee8466e64720bfecc5c543fa6089cb7ecc7ba413d215e9336c92764b7b27bd9bfc8821dab7b316c93eec87a3c109e1da7054b8b53cedb17dd9a6ec9d7643c220d16a6ecc7844194d75d9a8ec829ac116609f30f08832dc176e220aa4ecc29dc3c221e36a8ecc2004edb2428123908340411023da10b5b5db66171e158f239059b6616061e0304418297c15ce1df70fab95062a5b344b1060058b662eca1f9904625f3663c92343f04b4824a299b30d132c6c87922a9b31d63067882c4c129258d98ff585acc15e548d98600832d4175a086d054e822842f115f59b4d883002deb30937048882fdaeeb30c2d2bacc32d43be96759866482b241912168925a45ad66104e0a270b138226c3d360b9b04ed85a6c14764d59860087b2419920ac90ef8857c46a1d5959b63883002d2b34281048882e3ae2b3086b0535834cc116615ab04f997d02dcb35de90eaf5396610021619048c824046c09465984a18334af4b309650bc887de2d4b308010b6487a0413021fb1043882f742c92564104355316613b60bdb044d8566c3e3615bb1d3356166128630beb42cdd4848642705996258c602a0b3086b0535834cc116615ab355093e6614364d18bbccc5c4c3d4616a30ba98310c1aa60d5d05ee82eac16fa08b32b4c50e6611d616eb23a0834cc19660a1d288c556662e2608930f21923043d4559998af18584ad333171304358206c9a323bf305c982eacd9d209d3045982af4ad330beb0b0959a66155a1ead0460830d2b53308010b64876442d521d810f1082922853316c90b8982f4c3ad2089ca64cc5af4157a0aacaa4cc234418325fc8a24cc206c9ad17899b4b4834cc11d615eb0f5185a8c16260d13055e82df4bc316f1984799f4629e331773047995c661a666719845982eac4edd7b198b898206c87021de505c95cc663f321f44a98cc5c4c112668e8a18cc35043b017d198b6489e5c73ad6d198fb8824a29a33171306ae88adc12b96519847585bac8e820d33065987fb4103a51198bd58d1bac2331659051c82cf2fc331561127f578662e260bdd3814821ac17a66440b30cc79e43df146198b5a828c445815a1985218790c5be54a19ac2487602e4330c0f1eb990862c43316310ed850866e7c20c0ebe0cc21ac1a660a72b60cc24a411a60b690b8a550663c3e23211aa782f72f0331f130f8d85a6c11361e9b063d87eec144e1e790f298330c3bf14fe98b8982e4c1686081b0699855aaf7d321c505a256fa6153a0ca8b5f4c5ef43d054be98f898209c1a4e40e0b1f4c32cc2fd543e9865a9f7a6185a09f4aef4c2d743e261d8305c185e0c3f061fdd0bc997802b3d31f7d05ee5a7a61a1608eb38f4c56e43efa16a2b0f4c882ce28216f30fbe9f6a2ddd35ac905c953ba6100208eb0575834cc116609330b7985c2c3f9623213170856e415fa1dd93eb48d902d9d31dab392485eaae9d317330eb582d0ac9d316473c6487a6c10767250b474c5b242e261753046987a8c2dd65bc1065982b2c2f5654c90b8a55da6c79216c8b3b4c2e4c17a60a5cbdb4c5e34b642175ab5b4c27242cca0b85232454da612ea1e750f909f5a619821d80aeb4d852410016d698f5e82d0a9ad316c90b8982e4c611e0bd30fe982ea458e96969840d925a62d92171306ae82574c8d20b9336348a0fadcd3156b0475857acf7821ea2b334c5c4c19de232138a085bcc3be60d330b59823ac2bd6161b102b87a8ad8d30b6905a99a724a8d329730589591a62e260bd30ae985a8c45e60d12a434c300416ba0b5b0bad8226c15361f1b0bdd8311c14f608410f3c82cf415a2) (ReplayFast.packedGroup 6 0xb5d0f898311c104e0b3d05f18794ac96b0c7b053d8226c153617db0bad91b12e16b0b4305ee897142ad540b58ac295262fe6b156d0f1b57cd613924394b79ac2004d66a16190f0c833dc141e09b92d9add0d4aa696b358b899f4d4ba6a0a930f49904d2866b1fe505745f4d64e2e3ba0ae9adff54e4696d35859e85d0c2da575358b4a87892aa6b1713068585c2c1a6608b305d582bac1aba095d3b9c87a8a826b70110fa58332c15960d330459832cc10d641c90b8585bace3d20bdca51ac335413597235938b8357412ba1713298c91e148faa308ea61adbba42b557435868585c2c1a6608b3040d82eac15d67fb90b515c0d6bc320bdd0b518f0f410d57fd58b8989c5c1aba095d0b0e912648f0a47d5869982f4c75615bd58b89827742bba09a30ad18768c174617a304c98564c3c2e0837051b87c3c143e1d9f05ef87f7c15ba0c930b49976548daa4ed50f09825b4cca94ed58b648272412da6b550f0951b561742096d0b6496d54139242d53a2a9819410ed42d58b648784cc0ca15eb05f5821dc1a6608b304998312c17565d6904ae8297c1a3a171d04b48306415be44c9065a855bc2e4a1e89166e97d8413b55b55a92a85b22d6ab08010b64857ac3bd60beb0bf5834cc2e6608b30659824cc16d6094b066582eac15d61f0b04ae85a8c3b7215b905b485c74f2915e558b8587f2c9cab1db90adc95956a6d20800b32ac5b242bd60beb0699822cc2de667950494549563c2615eb05f5834cc116616f305d594ea2e8ab16130af5834cc12665d690fb68297ad0ab26ef166e52156100208f30b859815612921e490edc856e43e825448a7cac5b242ee615ab10b359e562d920ccb05d582bac1aba16a30f5182ea4b3521714a1cad4614da497d95868e82ba2bb2b164f38b2821dc194a7bd904b69e6528b2b78c915845e656882a5115394a87e54e4a217db041d9d48411361e9b0f6785aec2d361647063c821e411325f150ad78299453897295a78a8584aa52b3e712f529959416b64321063c821e411361ecf0497833643e3668450ab785b94be2a15af053285c54675a1dc4af8ac3004729a0b5ca78ac5b242bd60beb0bf5834cc11660cb3049985bcc2b960bab0575820ac1aba095d0f5182fb410863b3f053485c74ceca0adf0ec299394e82971158b168a39aa22b0c193db2829a42c2615eb05f585fac1a6608b306598572c17560aeb04158357412ba1ea305f685c7410860adf0ec29b794e82b0a5f0b1687db451cd4415bdb2829a4e3ca0c1928f2834cc2b961d850b0982fac2fd608b3065982eac15d6082b06ae825743d460bed0b8e8210c15be6de5052f8ac243eda78c8b6f2c79d412ea08b5066a85c343f820b5f17699a7967ce20a2d3db45c7963b0a61e4a8f2c57ac2c2561e58b09857ac17d617eb0699822cc196609330ae582eac15d6082b06ae825743d460bed0b8e8210c15be676532728297c56121f6d32745939610027d65063a833542e1a0941060c82d7c450a0a2d1f3887f042eb62ed3054d8581c2f19676584008588411697b658b09857ac17d60d33045985bcc17566b48a1b2d2f2418017d65bf0c82002bacb0b5d2f529959464e65565b08c821e2cacb16bb04dd8226c3d3617db0fad96b02e2cb4d393032545962d925a65049485bcc13e60d330459829cc2ee61f33045899ae4f1715a658b649719412ba50290bd5859a419661e733c5c571962d9209690eb49f2e2e8cb15ab05d5834cc116609330b799bc62d0cb16c905b4879a4a0515065993a82002c0cb08010b6485db43c266c490af582fac3fd60d33045985acc126616f3044587a2c16d60ccb057582bcc4e4216a30f5182da42e3a09690eb48208c2e2a1e490b24859043b020a210f02875e414f15ea586238591c9d4b089b0f4d82d6c10765ac0a352c78b495497aa58afe83092b54b0c9d0f295aa9613a60d12a552c30043b0a0d1115848311c2c8e0947044d87a6c17360b5b041d8766c589658a585d88ef04864948a585ad8f22c113608070506502961802158505d8876c41aa20c31042055c96c58a1ec8b392c2b942e2947258f16827d42bf60bfb044d87a6c2fb61f5b3b6050c9616a20840be92c58c419515d25bee287b22da4b171324c29a492ea4b0c0105ae8c9cc10f27925862c8216462996925b0e294f149449712585ae8588c2c5a5145065a857ec3ff6089b05cd8341c3b8e1dbb0566821e417fa0a22a512c8e9c6d5e15ab0ed582eac1a661733045985bcc3e560aab0ad9823cc1a5a78c4ac12c7b2416ba1f130b11858b4a28a15fb044d85f6c150e09870ee39eb1419520b2d054e82eb43bfa0c3305115cf1616a24448a9e2c200412021f013ce25f7162bf60bfb044d87a6c2fb61f5b06548b12cc43179c591d382eac116615b3047982b84b17161c58400936142c321e1911d382eac1166170b3362c7c0c3d7146c5962598ea2f58b1ec90bed8341c19520a9d0b1885732c58b17db0683832a42c620a9d0b66533162b321d80ba62c34cc2e661d8b0425901e2f18b08010ab6820743ee27d19335885ab412820c21057057d1616ba093d069e8305c3fae6e58b3a2cd1cc3be9474585b985c22f68b16c90b899f51412ba0d5d3c4c87f4c17522df4bea2c5c4c2b560bab0bd5834cc11660cb3043582fac2dd6356106898274c2d4551458b1695d62c28b15fb0ffd8226c17361f1b0623876ecd08956458ad582eac1a6608b30eb9856cc11e61709057087922c48b779905c9509162b5617ab0699832cc2b960c2b059585bacd0f20aa306a187fd2d08b0c0105ae8761464e66045843c828e418727280afc2c206c14360d33045987e2c17166740a3c2c5c4c1726081b050d834cc116608eb05358e3ccd3d21ea33ad49c0a29b0b72a111d35d6163b120ca8aac2c7b242fb60b3b0574832a2b30b0aa304be87a8a930b15a305d1934e2a30b08012c3c828642c321e19048c83464134e0897057b8343c161e170f0f80833743dba4c850fb085ae42e1608b305d588e9a990b0a77367c855b4b78217133c02928142b56))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb92b8cec798c1725519d8f4482f6c2b3615bb043c831e418720a39284682102cd3b45b928b251a762e061e1ebd4ec29dc1a224838b54ec297c1a22164eb94ec2db4d471529d8b6483074143a7c9db814972763e3a0928b64ec5b242e261e290f52826942b4a1da504b38759c18ae0cf705b78207c3b920829054985cbc95da6b1d0b8187c0c19de1e8f068892232d63b23e12b7687ce4eada0cb73bf694ab41832551d067782444f839551d8eb69ceb4b43a5d692f2a822cc15d616a3230e834cc10d60bdd05be85df41a261e750bf5832cc1055461d868582f2c9ca95a1d849982acc1a6616b30475857ac3cd6250cbe0ec5ed4c03a701d0b36881cc3d122cdd0ff18276c1136167b05bd9b322e03b73ad200e8573ac03b0cd911be5007678260bdd0435834cc2bd6430cbbf6c3004179a17cd0fe6827bc2dde0cef04888306441a2711505ad85d6c3eb6166d044d82a6c3d361f1b0bed8216c3bb62edd1ce2875c411320c990fa48353c1512650d0420858d42f8156ed8f4792234d5da1fcd0688833bad5db4aad341c52bb616ba0c0335b6951b419b215fd11f0954b4955a0cb73fb687a3c2b9e70ed15848311c8ca21646b876c33bc3ada4f0d0b7494eb2fedb16230f9c8306446fa098304638226c19760c47123e82ce2d6db17cd0fe693a342dde0cef0f4785a14eada0cb70488945b2eadb15e90bb69c0443e960ccb2cb6c34cc1166093338b6ce33c90a9516d86008306441a20b5b0bad87d6c11360a9b0f4d87c6c2fb6085b0eed90d94a71a1f75044c832641a9e2edd0468875c42f8253c90fa4551b6b45a1f15054a87f942b9e0c852a9692ab4196e69ad0677875b4a75a52ad1e099ceb417ba33350f3585b642d6626090559975a2e75b099916e254eb63d1e2af531c6877a4e0224f0d0fa58332c1a6608b3049987f2ce1ea5654b4d6c5ed4d55a1e8f15848311c2c8e0947044d87a6c173609db0b5d820ec3b36538d044c85ee2d55b52ad395652ab62bd2710cb956c7e24b95952ad8ef49c044b2ea6da90fa5572b6aca21ec925968226c1ab617db0bdd859ec16f60ca90f3c87e14f65a162505449ccb42eb61f5b054d87a6c14f61ddb369694e32f65b0b5d0f7e87db440e54b2d84ed8b372e65b0c0104208a2342d620bb10b16824c2da5b0899064c91ad41a9d552d85d09c4b4d09a1e8f2cba857a412220cb6b896c33bc3ada7e4d065b9a0e416ba16232fac87c6c113608c704c185f742b055a2d85ae8588cbc9a1e8f0b429a0b4174259750af4832dc12225f5932a687c6c2fba089b04638260ad05b0b5d366685ed4d79a70112cba87d2c1a66093311878e33c196e0c1926e687db43dfa2cb2b5e6c2d742dd215e90ef4832dc9b9a1efd3566859b440e54dcdaea88226c16b609db20e697b343fb6083b054d87a6c2ef61e7b26a8507361936535104cd57b361802436529c682bd419321db105d88353c53627aa0b566c2d7415c61efd06898cdb42bd60beb0b9e8a242d99b0c010f6482d742c460cef0eb69f934196e714d0b74995342fba087d0fde8260c118e0cc70b638226c1536159b0f8d85f6c2cf60b7b042d82f6c3f0a35ed04128222415120d4906548210412a217c0b2a6c2d742c46158319b68231c3dfa6a70b8a6dc044b2ea1f4b24a4975a2fc9b15e9288657936f49a23e13d469c1342dd272513886832daf49b0ba13426833bc3ada68390af494b641936099b054d8566c2ef6097b0fc283094104a0ae3050493362d09b2b0918b29d542e09b23e13d469f6342f72089931c68ac24188e0947044d82e6c13b61d9b29c6832dc2bd2176d3f0654e366f9a4364b1c6c33bc3ada39c4bec6c2d742c4616bb05dd8226c2f36167b05bd8311cbaa21ec70fc28ac243dfa08250b4185cf4411a1e89065b53a363b9a17cd0fe685bbc954a0ceebd46c2d742c4617db0fed820ec11360a9b0f4d85aec118e177b0f3d8591c2f721f851584821f4184a1efd0b4152236bfea7d0d29865423618020b5d0f2c85704167a3b690fa453c363ada1703380887d2c19960d330459947d417d61563058954c3658960d31157a50c363ac60b12be86de834196e15e916259a83447c2710cb286c30043d920d510ba88210413120ca8b886c5db4a21b7e0d3086cd58469e67010bf06dc044411a0ccb0565822cc19660beb0b7588162f41b72512e069a836179a17cd0416827bc2dde65653e06d2fd410f15c0d91f09a0343e36089b0b5d821e4a9ea172f3ffa9cfd2d01b700d342a856eae01b08791d3385cbc83ea7ff58ef492fd2bfeb0c0105ae85f6c1076089b0f4d85aec2d3616473022831e297eb0cd931205cfd616ba41f50f8d8766c11360b9b0b5d8251c10f215cf066c828e4167a173d28fa834cc3e967010a8fac21ac7dea3a68a0fadc0443e9608cb0565834cc2e660cb304358212c2dd635610b5187db486ca0bdb0acd856ec18f208990ae7879143b862a18aa7ac2d7418f208791d338596414722964a47ac33445ccd70f5a8329f59480a20cb6a07ac5b243d520b64afbac5c4c9aea08933bcc9a3a48e8167758b899de64d3320b9305218270ce06973758ad585eac1a660cb30b7585a8cd3321ea2a6bac5c4cf1323d1737349f514ddd17975be6c85b22b2eb096d379a5a5d63e2608272d529ba02a2eb1e2505c48210282eb0b8905f882102bceb09db0aed8226c1536167b0ebd92f828ceb0b5d0f898218ce4ea16dea53ac9a3c2e2572758f44832d410da09870ac38226c153609db064d8e19cceb164758ac2824448e4978758b4487682b0eb09c30b71820ca90eb0bc30b515c1d6180232810f64581d6180217db041d8226c3d360b5b0b4d876c4cf6b0a31042051ed618d20ad3056156ed618021e9d0f8d8296c130e0847042085a2418da1da1051885a72eb6b0c010f8d8261c108216890436566d613e25470b4dac594cbe8949b58edc856e413321e991f51506d63d920b5b0bad8226c153617db053d8d194195146b58ac285d443df15ab585ae82a1c130e0c4705969fc8410d942b5854d98382f96b) (ReplayFast.packedGroup 6 0x98b0525827ac1716161b279182e4c3da617c30ef28574c163a5b83055185c541226171f05d08210c1a861d7905328318c196a0d1f236196704170a0c2d066c87f642da20bc505049228c2bea16353c518226c3c4e16d30f298309c144e0a9b0f4d8596c2d367848bc51c30043e360a5b3c245228e3e2615fb0efd8226c153608272f91c249c2da61e52a791c5c4c1126156505a985c54122616e50af15ac8e8d02356104359c5641a661f4b35115f48e2d921f1d3dc15b48e2d92356105018240cbb3a5c9d38ac5e48e2d921713385e8addc12661f330699822cc3e9615ab04f98286c1aba095d351182e4c3e3a518504945a88e2d9217130b0e9b062a44708010ac08586412320d1904d385c3c12021f01066e87b74b1867ac3381187614df857023859287c943eee0b772f6885994b1616fc38b899fb0c112670c30f3b9cf0c3d0a0b232dc185c0c15c173c3869885c0c3bee0ae1068896e0c1292752121908788c58962b9d0bfb8307483861fc304068c3cceeba0c50a0e1d46c410457ec38b8982e4c1a62170305709c7f42f861576a361c779412097ac38b8998b0c172615773961c32142f8616a2b161c5c4c112678c2be61c31ec14f6089b054d87c6c188e1ebb296c9d492f187674305895630e18060d2d23a19430ae1870a852c2c5430e1a260b1333a19fd0e2e26089304e985a8c11460a8505a159d0ec6861712a3a1c5fb42e260d3121a192d0e1a260b1304e998d0e2cc60b92a1a1c5c4cb70616a331a082b842c2a0b93041987b8ce2867e4333b282b5418e971438b64827242e121f7133585f90e2d920929056a9300ce3620c750426821242ed17a438b6485c4c12660b330f99834cc2e6608b305e5856ac2ad608eb0ee5827cc14360d5d04ae8228c2ea60b930f8e82c7412520a1d05a185d742d7a6765063a5de0e10021e5504aa831d28f075f350b645ee0e872a0928adc1da574bc7a49bd3ec18787c3bee6cbd2a3e5f60ef3060a190afb991f489fa15ab0699821acf9f97983bc418300c2d4608a3064287a142c2a1577274182f3c89fa647ca741c56ac17560d33045987ecc18560b2b043582c6c11e61e4931be82f3c1002647d25be87fd4129a0d4d0b9085c7494f978838400834c49ffa16550f2a825541aaa1ddd047382d5c3ede0c9f0f4f8567c1a0208812e018563c1a2249031c77856ac17560d33045987ecc165608f30b26825343c92171d276e95914190a7d7ca481c5c7c880651038ad5876ac17560d330b99822cc2f66092b0479825243c920cf10fb8822bc68024c030f92878241a3e79dd0fd75700e2d0a1f030b515300e2fda0c8d04468350c18a144038b6485c4c1aba095d29fe825243c92797504b490d242ba60cad048953ff6100271fd04ae913f4c8fa1e19068c87c04c7fa1e4929fecf3bc2ee563fd8b64825a42d9223a7049487bccfb3a17130f7990d242e6615d30fe98292c3b8971fd8400856ac17560d33045985bcc3d16086b0479825243c927cfd0f0c824642d921f7104949a1942cd21f050abb5f3f66ac250bd045182c4ccd7a0abd0b7182f7289fb0d5d04ae85c74163a283f069985dcc3c9279750f79857cc3be6533d0b99832cc2d6608730b95858ac2c367f3ca5bec290c857a594105ee58df610021e21276e5f5f62b560bab0fd5834cc116616b30fd982cac103608f30b65825342c9a6ab90f2485c542dca4edcaf3ec2074dcfb1f710b56539f6100216190f0c829dc2d0a16b8bd3ede974caca77bd3b2e529f6100216c90ad582eac1a6608b3049985bcc11e637fb0ec0551f63bee647d8b899aef42b560d3304358206c6ac250bd045182c4c157a0d5337dec2f749f7b16e305c95def6128e5ea505cd8766ca5b17bbdb05e932f4e2b16bbd86ae82574e67a17132ade9e5d42ee60d3304358a0fc2ba650bcaadec5c4c13e6434904598574c14d650bca4dec57ace21250dca8dec5c4c2b560bab0699822cc10360beb05c98574c1a2566bd8b89856ac17560d3304598206c17d60b9306a999702857b171330f08790c98696cbdba328e3ba997b1685305e89c5c10d60a6b0699822cc2ee609f33cba5c2f63d0a669ca85ecd5841a2560bd8b428e3ccb2e97f3d840085c4c163a61e105c987fd42ea6094d055187884190a1e8505e85ccf6d7ba16c8a99ec20042e2616f30f79877cc1a6617330b5985dcc2b561dcb0b0d879241aba17210f9a85cd42afa0b1d3f008228abc7b0801301e85bcc3de609f3069985ccc1166177305e5856ac3b961f3304a487924cdba0d5d3c1e9a8e412ea1e75046085c843b01783d840087c043dba38ef045a822b414e9603d840091374cdba56dd0f8087b7487ba47dd3dee59f762d0a595ca3eed3c6453ad7bdd8b64824a4d7bb4f9504b4834cc3c926719047950f7612ba50290ad5834cc3f6615cb061582cac2e0659dcbceec7614bac959dd84ba879d42d4608a3064287a14116a4edd06a6878343fe94edd8b64859a417a156ddad6e99372cdbb08010f2a8255414e95add8b899a8e412ea16a3045182a142d7a746506ae9e5d42e1a17533a7487dcac9bb746504ae513763f96082b0459832cc17560cf3272e5437617d61feb045985acc17560af3272e53d7619e21648bbaec5b24143a16a9054651d7614d20928bdaec20ecea421e9b0b238ac22e6bb1f2d063a54d76bad2795cb1aec2e142b89435db1d4823442c621e79383a8a9cc11ca46b5046187d62f2bb1fcd2caec220cb2e9695d847582bac2dd60d330459832cc2de608f30bd593976f2ea095cbb2ed1a943e4a665d843c97c5418f17a5d8f8d93a942d356a5d8ad59d1941a6609331c6758976125215e50b8a5f17617f64b111f385b17611d60aeb0699822cc126616f3047996176719e7d18b42ec328c11d6596d0575541761802565128ce8b372ff3b0a410f2857e76100216c90b4087c4411220bdd3e0c85cc2f73b089f1dd08cdcc17b94b9d8bc283512e73b1713044987f4c6eea308ebecec5ccc8e895d9d8b8982f7410d60a6b0699822cc2b560a1b06ae85874f68a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x648b04a1855943fda0aa3066987f0c2ec60b992a095922e2e26545105c98788c163a164ca445c77a49981708bb58585b22a1171e2d14735822e2d921713328c87a8c2d46610b04a182f0c1726081b0699856acd6170d5d04ae8207449e5530b868982c4c861709630b319bef2ba170c990b225b42e1aba095d0ff69d142aa171ec905168f9c4ede60d290fa89102a92170d5d0ff6820746e1d610b8f518250c9bc17e0bac5283002bc1709430ab282be29c1716e53c285d82e18021ec90694858c4153a558539e287ac294175ae304005c82e18020c4704a38226c173615fb0ecd88a2c13e9740b84b28819aa81715850ba89102e17621f5b0f4d8776c15920cc90b449ec4ac0171f512b605002e113609fabff9c7a8c2c861ea30b518250c178615c3381451fce196a6b7304fa56fce3d9a1fbd1a0c52fce180267733ef954fce180246191f57877d2fbe708410f8d99d1416ba1623064d82a6c160e0bc7056685bf4144549f3966e87a2413b664a10bd6507ce18021f1b06838cd6adde70afb05938b3caede71ec905ad87d6c11361e9b0bed8776c6cbd4af3860087b2416ba6b7306648276c11361f1b052d85f6c10820ca904da830c413ea1da10fde857f466d950f385a892294176140f38afd82fec11361e9b0f8d85f6c3eb67132b3b9c78b42c6a0b512db9da44c17616b738f64857ec2ff6089b0acd85f6c17b6365eaeb9c20043b02348506705d5ce12da4192aab9da2cc9ba56573860087b243e3617db059d8261c3f8e0841065482a74f6920c6d060a87f941025767385ae87c4c2c461e8319b68231c3f460863044d9d6d2a4e70c0105ae8588c13b6089b0f8d8296c100e0d070ee382104181a16890518876847ab616cd0afe8327414457fb3a55982d72bf677bb3044d8201c181a572504a8827c49f917bb3860082d6c2bf60bb104e0827d2a7670c0105ae87c6c100e0d0705438261c3f8e38d7042083034165a0c9d0b44828c47ab6086d0b7e8204a836708210bb45face18020b5d1fa0821042d120a311f49857f473257ab3865291652b5670807060695c929567087d0fde85f02a5671e53064e8778c18461632ae59c300410827075064d858c4153a4ba0a259c30043e36489338595a2ce1742597534ac5c2ce18021ec905ae87c6c14b617db04c38311c10820ca9059e878c4153a1da10bfe831b2966716893b095ccce2b3617fb28a258cce18025145065a857ec2ff65825044d8566c3e360bdb0420964ce13e20ac8b499c28c43d6149338ec29c04ae2671ec905d890294d08141338623876ec18020b5d043c9e49418f156338f5198a4c2d45463385d8876c412a267b4b519c8c5c15d54a338b899424c19ba54330bd59b3a4196608930b75900cc3d45543386ae994643fda1ea30b5193fa42e26089305e99b3a412b940338b8993fa42ea60d5327e9c3574a8d20baaabe9c2fac162567d3abe487d228fa70c191a805ef4e10021731045882084106173d3aee982002a7a708eb0b75834cc19665118aee9c5cc4ff3a1f30a6e9c2e84b2ea74b8aae9c20042d921fb10438831c414e217d7061b85f243d2e6ed3068b857a4bd256ed3b16982294bb260b97068a8799483266e6939ba834cc12ba081b306958b4e1832158533a9823ac19d616eb069985ccc1966081b055585eacfea660d30ff68598c3d5960d38b89991a417257f5384ae829741a2a17ed066b8234488a567538b8987a8c2d464d530435829ac1a6608b30ad59e94c143617ed0f2199da29aa7171338a98790c3ea60cd73d29823441a66081b22295c54ecca6081b060d834cc2e6615ab26c987aac2fda211138895994e2e26745305c95e94e2e260cab04759364c3d461fed06a987ab284a70bc304e182f74ceca09d5063a5d14ee5861596aa29c5a8c6c7e77b8a229cbb74172e17653fc987fb42cc61ead05899014e5f6a0aaabfc9c5c4c17261ed32bc99e064beb157938f8999d64d6b209db0aed8794c11360a9b066185eec14f61e790efc5764e114a73a8b6c9dbba42bd54d938655855ac11d61ea328c982d0af3271dab39ba85ccc3fda16632cd85464e157a16bd04d65064e2fda5c9306ae57a4e2c921773047982bcc1a6608b30b59821ac10360aeb0ff58d15ae52756132e499ad42c5275a190b8950a4eb2261ea2be49c78743ca55c938b89856ac2f560d330659821ac103616eb0f51968642d4548938eda82102e127096d2849d024c2fda5612a049c35748e8215ab0f5185a8c1a66086b040d99dd28e2708690bc65ec4e18021ec905d88fd0416b60841044d827c4b6a17d13acba879b4a6ba09330f999e90c1a6608b30ad593e62b2274a750b515a44e3eb634c104fa5c44eef720a5ca889c32d4f8ba09f4a089c5c4cdcd20d5305895b84e3b7261e919d35d84e19127074ab09d35d4beea53192d405e84e3e660a6b31f15a84e3e06176d05895c84e2e2615eb0ef5834cc2e66081b048d82e4ce8271565232c5504e2b561dab069985ccc1116168b0b3c9c30ae0270ca53ff15404e2e266a23369182e4affc70c19388a57f8e2ac63364b7f1c5a8c9fc716eb10b994082afc716c91ab08280c120671590b8e82c741252161d381458f8e71e656e2a1f1c5db46ac20a0304818257414d670290459827ccfa4579e38b89856ac2f560d330659821ac10367b190b7582e4c3afa17c3215c82f72adc738cf2cba59b8e16ba1f130f1e9a6d2b5c708210be85ab8e167a1e53061192fa2a5c717130b79877cc1a6616b304758586c91c574e38b89856ac2f560d3306598206c2dd648e3b96182e4ae1c716c90b898285414ca09650457824a4611e0a6904e8825a42e3a1f1d2e32834cc2e3e0b9305d0829cc2ee608eb0af5832d4183617310b2485ccc2b2217790abc821443ae2098b05518347c195a1e050f61830b412260cd905719298c2cb20a350fdc98c442be94a638f6482d74cfc2089b0b1d8d5cc19521fdb041d82a6c3d3617470b238200c16795863860085c4c3e2616f30f79827cc3be60d330b99822cc2d661f4b0475857ac1216) (ReplayFast.packedGroup 6 0x65bb064285f3aa0f70bdd2c3a82e4a80f77029047e831d2bf777be905895beee2bd60beb0699822cc2de60bab38455eeee3b9a0bcd0be687f343e3e0b1f048f87db4183276bb04fa87654ba4a1f512db9596ee596e70931ab0821ac14d60d33045987d2c2b5609f3050d825b4dd777159280983572ed771ec93ef4830b43bf617fb35b982a6c2b36160705ed82b24447e08690ac6572ee174267c8b65dc229ce1254cbb8b8996cec1aba095d323493cec1a6608eb0af587a8c2d460d1305898354c16fa0abd381a53cee2e26086b040d82e4c16a632f33bcc56cee2e2615ab0bd59f5141a660cb304358206c2dd66244b69ddff6cfc763ba105d585eac11660cb305f585bac1a260b130b5182df412c67b9cbf1dc20042d92171320c9968ec3f620a710be49e64cc4755a3b8b6485c4ce1261fc9381d988ee1aba095d0ff6991a41726081b060d834cc2e6608eb373487aac2d467ff33bdc5c0ee1756737504598598cafa57fdb8b6487c0c6ac2090305018769c109e0a970435829ace2b20d330459856ac13e60d5d040e87fb4f9396ddb840082414160a09210fec5976e2b0a0d4f0ae78f04c17ba16430b4c8bd62a3b7220b04899076e513216f2bf6dc25b446c95edb8bf6835743b5617330ab9824ac15560c8d0b5687e443de14adb86ae94a7412b952db8ff68207417260be504945736e3d921eb11ab99f492e9b71f6d28a25536e89b664db8bf69860289b717cd3ab95e36e2c46093b0f038571c18d21e1d0b6192fa4119a1d8cafadc2d742bfa1efd0f125dd6e18021ec925528ac243cbe0c470b238251c11361e9b05cd82d6c10761d9b0ed882ec41462163114fa5956e2eba16430af185f0c1945695b85ae8761469022b092ab25856e3b860c05040282f742d3208f9173e87ae2acb70a310b1892d228cb70b9305ee85f0c2c860ca2a52dc5b242e2616e5056c90a6cef360d33049987a2c3b160c4b040d9bfac170a77eb0b85822cc1996171504b28559412520b930b3485f0c2e09779b868587d2c11d6529b0f5c5ee6e3e2608e5052a820543cf21e5306618a9ca87370c23059e5f66ea69215f4aecdc22ec18f6435ca6cdc5eec3f76089b0f4d82d6c2d3668b118c05a66e2d920d0b0f85834cc196616f30ff9833cc1252469b0f04876743c91669b8f729e1428d371ee50f0485da2b53717511a7282ec295370a2d19ce5ca6e993651eaa94dc5c542aca5a1aa14dc2b64c4357c9b8ab69b174dc36789aa64dc7b2418f664b5044d858c4b6a1789bb68d82004813638cf2670856e415324548a04dc5c4c12661f330559834cc116616b30fa58786c14361e6b0b8a8779417261fed04a18328c19a61dc338f05b46e2e2615652d0d87ae499c21ed90f9982acc116616b3050d879ac17260bdd0be18590cd0b96e1b868587c2c1a660cb3049985bcc19e6585cad0dc5a6416f23e0b06515c86e2b724a0b0f025886e2de61ef304f9834cc2e6608b306858292c3e660b8b05c29dfaab0370801040d8286cbf0a0d33045985bc41a161f33250c5bfae3b160c4b31ae5dfae100215b92f2485714bad20c212eb95afae3f9a79eb3e895cfae10020c990f5c961243b721d810b2082904ba161f790bc282b642cf179eb8fe68d7bca6b969eb85d082444f2ba0bf6a8f5c23443df161eb85b8824a283d716e5056c897cabdd716c90b8987a94134a15a50ed28772410520a93157a5abae71e67bbd0f3594bae654638ceb175d514c12b942eb852f87f34b7a95cebb3b994fcad9d71ec90ed882d6c113617db2df495612f1d70b5d0f89878f4127a0d3d0ec182e0c2f061f83040b8305c3fae0d0f0bf787f742f2620c7337156daed29615e926b585a143d0a0b232dc182b84136657190ad9535aec4d65e6b0f818563c3e4a0b25045787ebc19e21d630f04826b42c9264490555579ae2d92506b11d38fb3c12ba092927d590d24e73a1f0305328563c3e4a08aeb135c7c0cca3230ef0ac792caca0d63ecf13b7825741a664fab04d9857acc7560ae12201541ae2b561dab069985ccc68020aab2f3e53eae2d9217131f6789dbc1aba6b5111d3834cc125248a105e990d22c75716c90b899da2c2e3e0cb53b9589dbc1aba095d35a888e9c1a660bed068e8347c125217730af587bcc869217330fe99ce7417a615d304398262c18ca0a6505518244c115e17790ebc832b42e627bd30b2485b44120a586305048761419b21695062a821e42d761ebb044d82a6cab0a78a3042d923d2ee5715ab0ed5834cc2e6634010bf985e44539d4b2b8b6485c4c13924c2b06ae856ac3b561fab069985ccc2d661ff304458206c1636160b0b458252c155616cb055685ab42cc60c130eb192d2c611e0b9305cc9699417ca08490b8a820cc2ed240f50f1185f0c16621679067c530ae2e260bed0bf687fb41a3e4b4b3ae5856ac3b560bab0fd5834cc2e6608b30b598206c2f66094b047985b2c17260be50b8a90f2c2d9273d305b2859a49eb943cb85e7827442f8617310bbc82a8aeb9716c90b898fb3c4ede095d0699834743e3a1d6905b4825a4176617730fa5857ac1726173139e985c542c920c1b0b0d829942ef21579065685ccc2d6608af05518244c1316176b0ef987b0c15c608230f029c38c3b0a0cd9062a82a5410f216bb0f5d8226c15364be933f08351c146a16590ba18238c2cf94b4bbea589dbc1a6609b3057093e52fa9715ab05d5834cc11660b2b040d856ccc9160ae1288185c7ad29716b72d489052c3e061d850ac75052ef09616e90f74827a43bd20b1511058d0043de60d330b9982ecc3c56172b0fb69c454a116171f068f9a1241a861e230628859342b3a0c8cbc25c7c0c2b1e0c190fb6941743f5e7f8b064282f3aff17418b0ad5876ac3f560d330b9985acc10361573055585b2ccb16174f3f4585ab4155a1d7106318758c159208af0bb2979d2cb1717133f4585ab4155a16630eb182e4c3de209e538a45062e1aba7e8b8bf69422c1a3d6e8b8bda91a729d17081d18475da2e7d9e15ab0ed5834cc2e660b2b040d8582c1236))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b057587a8c2d463bf3314987a5cca8e0cd6ab6bc344c1626096305ee87db413c667593d59931643f2d62d784d9856cc3b660d330459832cc10360aeb0bf58d15a89af16c90b8987ce4cf2e79570b52856943b4a1d67062b8595c2dee176f0ef785fbc183e0a930f49832dccbb65a5704889f59c114a17250b9782ebc3ac639c539d682c4c117257470af55e55e596e42e70bd88229c3e2e0a5706ab8575c1a2e15eb05f5834cc1166081b057587db477e655d2ad2bc5b242e2616a50ad2876943ace0c570b2b85bdc2ede1def0bf78307c15261e93065b9976c12227d67045285c942e5e0baf1ce29ceb43d3249b51f5195d1c1a156797840085b242e26086b06359af9c1a6617330b52856943b4a1d67062b8595c2dee176f0ef785fbc183e0a930f49832dc1a1608eb0af5821cc131609110b5182c4c3ac6172f04529f59c2b0a15cf06a787f0ce43678670b6c971243b717c97a40b9a25c10d66be706998259c18ae09b3358b9dc5ca1cd689784009645c2fd640e70659876ccee2e160105809c05c11c17717840092f9cd62e2cb70f0085c0411c16b178b6485c4c2d4a15a50ed28759c18ae16570b7b85dbc3bde17ef060f82a4cd02e0cb6ac8bc5b242e260d1305898598c12c60bdd05be85b8c11fa16a3047582bac1a6608b3040d87f2c17261e750b52856943b4a09670eb38315c2cae16f70bb7877bc2fde0c1f065b92f9cd02f75c70f475205e15ce79e6b80bc5b2497ce162935f390b9c2bd60beb0699822cc10360aeb0f5185a8c94ea1fa6b5f3d779c2e254be78b6485c4cf3ce5d692cf3828a4bbcf086b0535834cc116608eb0af58286ce6f579e78fab999a2b3cf16c90b89975a4145252472173857ac17d617eb0699822cc196615cb0b558206c15d6082b0b519094c172654530ff68297285cf1713068982c4c2cc6096305ee85b8c16fa0b933b709700ab1cf09332d0e9239e1a66096325d45439e96ce57672073c2fac2fd608b3065982bac105639b0abb3c344c1626096305ee82df49dd25c02a5b3c21ac3cd60d330b5982acc8c397d678bda98074974e0d4f3e339599c10d60c6b069985ccc1a1608eb0af59a7a4149609eb0edc87a8c1a261ebd054c91e9aaccf7c2705f585fac11660cb3057587c2c3d4616a30adc8590cb3d17c67bc339f09c17d608b3057587a8c2d46164316785e19e10d60c6b069985ccc151608eb0af58292c13d61ea30b518344c2c860b7d3dd391e9e474615e2bdd3c20043c820a410fbc52e9e10020979269395a9c10d6166b0f35834cc196616b305058342c195608eb0af59b9a411560ab30f5182c4c2fda0a430eb19d9242faa16411d2e55a9ef84e15eb0ef582fac2fd60d330b99822cc1966093306258582c3ad60aeb0f8587a8c2d467f27052182f7416fa1f7d0ee297924175e764906229b272fe4f0c0105ae85bbc16862b9d0b9e87af416b65849044d975cc3e360a5b062383104167a084114d8856d4f0e94d27a91385bbc573a0b5b0fad8226c3d361f1b0bed8776cb44e1deb05f585fac2e6608b30659875ac15d61f0b0f519b5a43b715a27858987db43ac64d590b975489e2fda60273a139f09e16261f6d04b18cd1440e5742785f585fac11660cb3057587c2c3d4616a30adc8290cb3d160278400821ac2cd61e6b0699832cc2d660a0b0685832ac11d615eb045582acc3b721ea3058987af43ac6764920a487d0474b975c78f9c9a0e4194a1d85157a87db461263bf93e065c71e2d9217132b2385a943d4a09a50ad28259c3ace0c570b2b85bdc2ede1def0bf78307cf98e0cb711f094432858f0cf1176e5f31e3f1278c733a382e84c98e168522635931eb2ea44c7b41c87a3af18f0ca5045285c943d1e172f05d785a14b2ea73ad1ce29c04411721f4b2ba3c34cc4ec96747a5a387eac2d6616cb11f09c042968f7edb0b779151c110a0a850b4287a141a9e1e8f060c97bacca8f46a52d505151e4eea0d3304359c04419960acb0459832cc17d616eb068982c4c2d460b7d21fd5591ed08e7247265d5191e3e260c272f915691ef5662b09143a9c942e48f0c850acb5491e2e2615ab05d5834cc1166086b040d82c6c17d60b130b318258ca37a507ab423c20042d9270070b8887c4411220a910f9387a9c2ace1f670bf38205c2c2e1601058087f24d40e1ee72343932ecb30e15ab0ed582eac2f560d330b99822cc1966086b233d5661e2e260d5d04ae87fb4163a45d105c9834cc1436156b0475857ac11660a6b237d51a1e2bce4cbb0b8982214150a16850f4285e9c3b4e0a2d288398c1c1a6615cb0b55821ac10364507268c8357412ba1fed044e8574c1a261deb05f585fac2e6608b30659875ac15d6082b045182d0c2eba09d5045a831d2c60f171305e5856ac2bd60d5d04ae82c4c1a261fed3b3d5141e3b560bab0bd585ccc11660cb33d3d5441e15ce46a506889a16495221f2506338758ca9b20b13057085fac19661db2b503c5c4c2fda7edb32c0856ac3b560bab069985ccc1166086b040d824ac17d66fe10589942f41aa64fbcb803c5c4cc5f665193efd9136cfdb616150ad582eaca37a0d3304599c56410360b1b05f582e4c1626587521fdc258c17b97dfbbcfd856ac3b560bab069985ccc1166086b3b7d5e7ee1aba095d040e9f3ec611e0a1b0699822cc2ad615eb053591beca12576fb840d875ac17d64a7aa37dc2a14162650bd04b182f74168652fb85be8228ac5f716630ff693f4af9f7171305c98574c1a2651bd0af5835741a664e8abc7dc32142aed58fb840d8586c1a6616b30ad5877cce11540fb8ff6835742b561dab069985ccc3e56086b05558246c1a5a0bdd264c8ccfae6f74b430b5154dee2e2608930b3196662faf7098b0f5585dac8532757b8f028208aaaf7171328de82e4c1aba6969060d834cc2e660bcb0af58772c162608b539ae5b9ee13e60a1b24855d9ee12c61f2d0ae9901ea8cf7081b3d3dc75ac17d616eb253dc5c4ca17a0b130b318258cfe860b92ae3dc300416ba16550baa87d5411aa1f6706ab827dcf776) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f50fc556bbe2dca78510fa58332c1a6608b304358206c17d6356135db533be2e2616af27a7829bc2dca56af3957563be2d7609bb044d87a6c3e3617db0fad9843afedf0c0138e782d72dedf1e5f2eb7831bcc28a0c0105ae832d4a2de15f5043c831e414720bc1053e9063c16795d6fb2b7919bc2b6e756f86789dabcf4dd656f865a9dabca2de0879066c9cabc2dca082ea8b7c30042d7609bb044d87a6c3e3617db2d5987d6c58964632a337c7db4e0257a6f840085b243ac6692f04899a33c2c9209490ef5822cc18421e090b99827ccea5e09290425879042cca0b44a437c2d74156a16b5059e9e8bc58e60c46afd7c762c18960b8505e25debe2d920d13285e8240c1a46086b0635829ace0520d330b99822cc3e96171b04f985c54106609652e4e596be100215eb0ef5834cc2e6609330f95821ac15561d81069682f7411e2096304d65dabe2e2656af8f718278c17267029050d8258c955f08b334675cabec95e0d330af5942f418d6166b0b99832cc1496178b3c57592be3b160c4b3c57c2e143b8958af8bae8280c1a2615eb06998762c170a2764bf97c327414d95f2f860087f8c3c4a177b0fbd823ec1536159b05cd8326c2d0e095b0fa382e1c10820b2d0ed08200c199a0a6cba97c20043b0209330699826cc2ee664b0b497c5dcc15e60d330b59821ac10361feb1ab082c4c8f6e0d12bb17c210c1a6608eb0651518be196a15f4bd17c3004b85e0b5cb517c22ec2d7608790fdc8261411b1422f8af59d3143bd55c2f8b1a828d472c94c2fa3ae832a2e85f0d332a17c57ac1a25642f867882522885f3b3f0b2e5e0be2e26089331e78250c3b0a47cea817c2c4cd19e15eb0ff5822cc1a6616b304f9824cc15e67d18a3e7c300416ba0d1129e79cd3ce39e08cea9e7d573c199d63cfaea785db41a2245cf0ec29573c929e0cceaae7d0c84ea427ec0a2e7c300416ba1d8539a793b3ce39f77bd3d2e99594ed9e08790b1a828d462994ecfa4a78233aed9f0c0105ae9def4f4ba6565063c98b3c2bea0ab50b5a9ca02c59f0bfb2e9287a6c10321f5b30055333e2bf61ffb044d82e6c3e360c470edd99972d19f0a6b05f599702e19f72133f279d04ac19f08010b64824cc2de661eb0ec053d3ebfea54f5162585aec1376089b0f4d87c6c3eb67e0ab9a7d0c84ea4241412b5b9393afa9f1ee504945753e1a224d4eb6a7c56f418694d4fab27859b4dc9e1f6d0edb87614d0b20b3724a7c5594e29f16630ff69613ce4267e4f8f0d897d416256e4f8fb6856da9c9f0bb10b1892702ac9f7a4f0f2f924cc2b6d7a4fa687876dcd09e1d853d2e97a94d0b26565048d9a114ccba0b370b99822dc2e6e1f3704659382ab09f166310855a13e3b6e1d850b3187fb4d0b27413059b5fe3e100216c90fd8821c418e20cd70b6b91a943b0a0d113d2e99594d0b277bd063c821e4d08a665d0f4b8226419b21f970acb82e5c14ca16e50b228be642b89718fa5fb9e83ca9b6688ea0c7c311c80160d34af47c35744bea15aaa747c5c4c11260c1d0f21923041aba59853b28856ac3b560d330b99830ac10d6092b040682f74197a088caa47cd58412060a0305358c80495b5688f840085b24ba1e1fb104388335c961e470f347b825b49a1e0d1704819ec3a8e1f166d2d875ec3e14066a58ad87d7a4c3eda0d16a587c2e84e622530f8bb682524997625f50bb95743eaa1e6d0f84b69a11a9a1f1d85060c9422aaa1f16c90b898d58412da590f853594164e2b208b31e8b9b9eac21f2c4b3f055043e2bf61ffb044d82e6c3e364132bb07d0f8c2eda6b22b307c5b24659e1712bd07c5b242dd21ee904f4857a43bd21e15068a83444d7ee740f30405303e3ec60b44ba07c20042d921fb106388345c3b0a500f066b87db4a115500f9ab0821ac1a661f8b0fb69c04c77f216d73cc4831e41a8608993fdb87a5ad7ef096d205b52fde180668f6b9fbd076c441553f78b6485c4c2d4a1ea504d2856943b4a1d67067b85bdc16de17ef040f8307c3b920829247b965dcf5ee0c03337b9a134955a0cb70fb69691acdef0cef0f3699adaf5ef4af706779abde3ada7976a57bc7614955a0cb7058887db4c9ee17150b74877a477f275b7043c593de3e960d3304358d584d1ef096d335b523de179a17cd0fe693a3413de16ef0677834443b0a5ea532b29e974ecba172f26bb9a83418f208790b748306411320cd9065b984347c994d778652832dc2bd2610d2163515de11e20ae0bcbbc5c0ccd6d597786529a5de955a0cb6a4bbc7d2c19960d330459821ac17d650bcaf3bc5d5c9ced6e77860c991da9cef7a770f5b5d9de1a6616aaab3bc30743c86568106ae5e9de19ce169f203b8763a94ef74770b895c9de11d64c77328c589de3fda2b3ea13bc3004953669e505e0906d298ef710911055d1de13a60b7d3814591de3b0a1f39341c8329455e96877869985acc2ee615ab0ef99397280ef1e112e3d5fede3f32164505cb5bede17560aeb06ae82574964255b6a3dbc5c4c3cc6156337de5aede2e260d13058987b8ce33963b7868993adc16257db78400824243c920a210ae25d6de19b2396caadbc5c4c2ba60b930ba994bec2e2608930ba98208c114561b7840085b243f6208710b248345a9d6f172f2ff182ebaad6f7b5d162559ade2d921713205b833b415da16ed052e856ac3b560bab0bd5834cc2e6608b30659821ac15560beb0b75922dc190a0a2ea45bc7a8c2d464c991a3c82f72816f08010b649c71c2dd21ee904f4857a43bd21e15068a82c54b1ce7c970bda97f5c2e2216290f9387a9c2ace1f670bf38205c2c2e160105808329cd7ce0911316b83384cc6e42e705f585fac11660cb3057587c2c514166378ed392a443b0a5437068982c4c3ac60963063382f743eda09e333ac9eacc98b21666aa1bc57ac17d60d3304598206c15d61ea30b518efccc52617a732a387b9abfaf08010b649135c99726b1735f38b2dc2f621fb106388229c3e2e0a5706ab8575c2fae0c37054b8345cbb262edd0ec282e5cadae15eb05f5834cc1166) (ReplayFast.packedGroup 6 0xca418b6485c4c126616f30f95824a4103a165d0ae982f4c1a261deb05f587fac2e6608b30b598272c15560aeb0579b460419467d190b5eafa03088308010b64827243e3a165d67c0834cc3fe6086b058d961d417ba09630589940bc3fd69e810b5982bcc2c920c21057082504cb5dcf818b6485c4c2ee61e4b0fa5823ac2bd6171505898344c16ca0963065685b8c13a60bdd0b248328c18d616690ebc85ccc131659c161c0c5f3c1a5e421efec0c566c12b5bd818b648348c140609031ab09c0a410d60c6b0535859acfc720d330b99822cc19661ecb06558202c2e3609f30455afa05a302092905f2b8603a303081d0fb88e973c3031f1d0419a7a0418260d2d04d66fa0610020941061a67a06100208f10424906cc15c18e818f9282c94165db6818b898224c3fda166338679a33c11660c8b0ac58332c13560bab0fb582bac14f2165d6e408280c6ac2086b0635834cc2e6615eb04f5978c3b90308010b6485c4c1626502f0af5877ac1a6617330f958272c15560d2d044e95da4155a1d690b8a825043ea60c3505708328c2eba0a213abd64206100217136880acc0411261fed0b319a33c1626502f0459857ac3bd609ab05d5834cc2e66165d0f9582aac1a5a089d2bb482ab43d5a1e0904a0833c4dfd60a2105706cc06100216c90b899dabceade0d130af5877ac3fd60d330b9985acc126616f30ec58312c3e56081b055582bcc170a0b933e8c96a7c13ca0d2d05109cd4415c260cf049482504103a16ace880c5c4c2e460a031ab0821ac18d60a6b0b359f8e41a6617330459832cc2ee61f8b0655857ac3c36087304858262c14960c8b050d85e2c11568c0105c2bf004172676af04f29cabce6a277af3edb85f6414f2491efe00c7fb42cc6584f050a834b4fb6e45770f56630063ac60cf10489859243d8a7fe13b5769006ecee5768e200de37cf73e679f37cf95e7c12da53ff060191a742e060a030481877dc18be165f048f970fc17ba086b0635829ac1a661733045987d2c2b561e1b0b8d827cc1436755f375d54ffee07e1df7062f8597c123e1e1f2e1f9136c173e66b70ee682f34105a179f0ec299594ef7a7a5d0b899ebfc11d60aeb0699822cc10d6081b05f594c2af5ff171339bf8224c3fda16630589857ac3bd60beb3909834cc2e6608b30fa785aac10d6091b066582eac2cba4f7f05ee9bdfc19461f532bb485c52deff1dc30fe753dfe16ba173d313b82cf43cca0caf0f92999743f32649eb9bfd35fc194a1f250592826dc195e756f0437535fe10020b5d0b8994afce77e723f2b1f961fc2bd61deb05f5834cc2e6608b30445821ac2f66168b04b58332c17ba7e5f0b9e8590c12c60b3d0651857f42f8617d30bdc859e42e2a089904b2833e43b7a17410528561fe2e260b13068998d7c12c64a770f718774c10d60c6b0651834cc2e661f4b04858262c2e2a1d7936ed87f3ae77f17130bae97afc1a2616e305be833f417260ca3040d8306c2c360d330b9985acc3e9615ab04c587aac3be6541f0fe757afe2e2615eb05f5834cc116616f3040d82c6c19960b930b719a17c3f9d52bf8b8987d3cd0b250bf0bae912fc19460b7d04e19b64c1a2544bf85a193fa43ad616e30b99877ac1a2550bf84008300416ba723f209f857ac3bd60beb069985ccc116609330b798762c10d60b1b04258332c17ba173d04b182cf42bfa17b93e1f822643f320859065782104e8be1fc10bc2995243b01413f8b8982c4c1a26096304e99c2d41945563f840d8286c1a6608b30af5829ac947f43fb05895c8fe2e260b9338149239c10357c3f8be187f3ab87f220b0b79827cc3be60d33045985acc11d615eb05358586cc6bd703f840087f34edbe15810b0c87864123209010f8087b74e4ee1ea30b519a77c13d215e90ef483454441616f30699826cc17660a8b05e5857ac11c24e5904ba82b54822569df8b899477c3ea65d5ea8efdf57c9466608b29cf9cb0ce9c6557b04ae5db7e100217132b8f8795412aa0d0104409de0c91160bcb0fe5834cc1166081b05d582bac1aba095d0f5185d4cf9f578df8b89827742bba09a30ad18768c174617a304c98564c142e08370ecf87f7c15ba1693052f87f342e061d6d2eca9cfdc2c25635f8efb8787cfc3d7d5fb8cf9ae7ababf559925198250c5eb1755f8ee682f342f9a1723069185e7c173e1d853bde99594f4ba465f3f2fda164d08a665d0fe787d3c10de4e0b06575197e2d9217130f9282c94195e086f3a2f82e4c3cc61e65066985c542c3a7d4eba2fc7b8c13ca08330b8a87c742cca2320b42fc5c4c17263e0b0ef2820cc2e2a1f1d04b288c82df3f0a0f044f95c7c3f3d579f8bb794fdacf3f08010f4097a7af73f080105409067ad73f639f29cf90e642d45539fbb4f85c4ac73f16c90b8994b8ce9c60d5d04ae82874c8d253d3049482e4c2d4615e52ba09f5eae33f1f8d27f192a7c2d45419f8b4095c7c15cd5e9f8400826049d3f571f0fab5da7ef53e0bd304e9895cc12b97a9fb7a085c4ab53f09e50f718e6f2953f080f05e190af4a361629f8f6482d7413fa16fd2a4f9327e16ba15fd2f8f5527e19d215ccb24fc57f42f71449f84d9856cc3b660d330459832cc10d6081b05759fc7e2fd67e1eaf8fc27f43b416f1f85ae912cc2fba6572ab8fc7f34d5ed671f8bda9c63c3b9a0bcd0be6820b4ff1e421f110583174fa3f16f304f9877cc1a6608b30b59823ac2bd60a6b0b0d9f87ad23f775b23e75247e100217c32ce091b0c124217d0bf0fc5c4ca17a356105899a87c172616e304e982f74157a0ca2b50fc5c4c14c60d5305ee82df41945421fb9f78ac24d09a16470f4d820ecd7dd541f8b649607c2bca781fabb4910bab03f17150ebc82412903f086b0f7582f74cab60963255782baabfdf4977068985c542bd60965069982c6c611e0832adf7c250c929d6bef8ec28b12ceeb573efbc17876141a2247cf04b69bdbcfede0c2f2c77821e418f20cd9044c933bc14ca5aef05379851414720c393d1782fd4edde4eef8fb6876daeddf1d63067882d14bf76))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf118b6485c4c19da0aed05078227c153e1edf0eefa9c452e23095f7388c5f358e21a711f588b1c4612da8711852ebec462b560d3304358d584cd6deb118ee682f343ebe1d8525529def4f4ba7a7d31679fdbcc5421eaf0652859b4176e15e90b2e82eac11661d6334677d4461002579f41f085ba43dd209e90af4877a43c2a0d15110585bcc3de609f30ef9834cc2e6608b30b5982ecc12e60a8b0f15832ac2b5608eb04398262c3b96172b05358586d542217cd062e8217534221e5505aa83404155a16ad0eb187bc3342378eb50089f47b5423afe16c08b4844f1d6a01139e074846100216550f2a825541aaa0b550eee87a7c2b3e0d010440823742dba16b7068f832943b0a1e2d25529951ca116174f0b3696dacc215d811e808859543d3e159f0b8f85adc1a3e162d776074046f1d6a01104b69f47b402309f70b87878dc9cb21e770bfb832943b0a6546d7f0c200412da9be143f0b0f843c3209190f8085f458fc31e050abb61f8610021e5506aa8340498059be184009a124bbc21e430f118280ccc1e0a5d06869a1e412aa164ce1f0cd584ac6583e18400a3c85bdc299e10f0c82465b3c2f5e10b168203bebc3171334249cf843c8615ab069987a2c10360b9305e1a9383b3c31e2d0bfb66787a3c2f1e104b6b3985e94189e18f4d8796be3c3162d0b8f6c78794c27edae8f0efb843c5a0d1f04b6b07869fc68e61243aa0d837dc3096d4d7077b8724c21f8d65708200412da4fe34d708795416aa08dd0b6eb99842d460bc30b89963edf5420b92cd70dcf04a12657e32f4772b86100215810b0c87864123209f7068785c3c12020cdd0f6eb1d843c6e0ca504b6b038589c273e141b092a7c2b560d330f45a93868d861576e270f63841aba095d040e9983bb1c317130ad5876aca8a20d330b998206c3ad60b9305a182f0c163a4244e070c5c4c112683610bfbbbd841806a160f7b0d17043b5617330b459c30c3cee09853dae90c84e4a22b9ce3b0c5c4c2eda4fe37eb08224d06c238ef0ff68598c2b561dab069985ccc3e5609cb0555b0d86186a3672c1b0d0af4d091fd61a3c18e3bc2b561dab05d5834cc2e6608b30eb985bcc3fe60c4b0ae5830ac3e560b6b040d82c6c611e17b30b458212c12560aab0eb5856cc11e61fcb05f59488b42c31713298c835748e820bab0f51822cc1aa657d2d730d71ec3d6dce61bab9a3986140609037330b59866ac233732a4779986100216550f2a825541aaa0b550f4f8567c1a0208814350729862f5674e3065994e7c2dd616a2c930c200412da65196d509fb6c2fda15ab0ed582eac1a6617330459875cc2de61ff30f458312c2b960c2b0f95821ac16d6081b058d85ecc2d16084b049582aac3ad6091b0ad9823cc3f960beb66d0bee85618216550f2a825541aaa0b550f4f8567c1a020881046e85b750d42faa10b519d38ca73dfba18400856042c320d1904fb8343c2e1e7023291182035db4255990b319d04cacee0c030f3b85644130a56b740d07b6862e267d2305c973686100217135f5082035fd421e19048c827dc1a1e170f0f1b832943b0a0c1978d082e4c2aee17c323617c686ab3216633a09959dc18061e770ac8a068686420bb0ff50cd584eae5bea1840085b243caa0d5505aa83404b0220aad0b56832341a861d630b5497b6c18a186a1860196dabf5431fed0b3194523b543080172509e3ade9421619068c827dc2e1e17f70407a07043b0a7a7d05bb8758c19e20d450fc58212c1a6617330ed589dbbe94316c90b899c01cb21e3560f250c20042caa1e5504aa8355416aa1ddd0f4f8567c1a020881046e85b741a3e171f255287614b6d67a7d3fb7822bc194a1d63058985adc3bd60cf1326463c8610020c0105ae87734179a17cd0416ba4842caa1e5505aa87a7c2b3e0d1f0b8f92a943b0a62cf3d3e9def4f4ba7f6f045798a84172a0ca50b368f9c42d6e0b5b044d8296c196a15f50b1a828d43ac60cf1042082cf4135a0a310b1c8768529820aaaf490de3ad1d8281c104b6ac483e243083528f06c4876182f8c13e8f85c4dc04208934b108d58410d60d330af5a9084194a1f252e4087cdc3dc61d630489658862e26a8210af5877ac17d60d330b99822cc3e560b1b0555875ac15d6dc21040e859743fa615d305e9834b419465fef264c82d0bb84316c904948c23c17cae4210f71820cc2f86a421065285cdbc8435c815210d79dc843e0c770baf85b7c3b0a0c190fb69542b50430b1306898758c15c61ee32e40979dd8f81e0218b89baf041726081b050d834cc116615eb0535942f46ac20ae305899c8fcbcee1d6304f1972058f83421f063b876bc3ade0c190fb6919d3d7831fed0b3185975fb821d650b8aa8f041626a4010af568f062e46356132389613bfb8308010b64824a416d217150f32b67041a661ecb0655857ac162609031ab0859ac196608ab069699a63b38308010f95821ac1a5a35610589877ac2e661573055582ab43d5a08c10f786070613ee170f0f1b85fdc101eeec1a552832943b0a7f6ec760c200418020b5d0bb6b13042c320d1904fb85c3c2fee080f255287614fede62cf3d3e9def4f4ba0b9505bb8f9c416b6089b065a857d42c6a0a350eb1833c410820b3d06a2828c42c72084b3c51a53062e660a090fb9859238983449f5860a6303f1831f4b0665b8304159598c1c840ada057b02fd4141a0bc307f6829f40d860c56ac175617ab7060c34cc11660cb304358206c17d616eb3f0f67d062e268f4165208774ce85d8f418b6485c4c17260c1b0b0d85ccc2d661eab0ef99e07bf68316c90b8982f9416d21e6905c98206c14360d33045985dcc2b5668cf0b24b0d06195a165cc1a0d491df281fd4184008758cd25e0cf12a6c82c4c2c9215eb0ef5830841a66173305708762c10961e4125ce7e5062e268e817b2082e4ce47e081b060d8586c2eba0d330b9985acc3e9608eb0af58262c3d561df30689833f416fa0ca3225f9507d8701f6418b6485c4d0882ca410699857ac16260d1304b18574c2dc6165d05ee820745a9d) (ReplayFast.packedGroup 6 0xbad1769834747d0e5cdaf4f8c30042d921ec905aebf3c410821f1b064d8266c11360a9b0acd82d6c19b615fb05038561c3d0e17370bf8827d43bea0b2d055487d4410d27a2f7538824a43d621e7d0f7e828242bca16d12b1f82eb5b2e20d1d046685f0c2ed20b8d3b1787fcbf9e30b5d0518afdc413ea1df50fde8cdb43cfa15fd0b7e958fdb2e2f8f1044d82d6c19b68f70fc78de28c83e60a0905c482634116e1eb155b887b8c2eb60d13054d857ac15b60d33040483114bf5dbf718efd82fec15361e9b056d87d6d1ee317f10fa887ac36ee30bf30bf9a5dc61a66173304358206c19d61deb3f0f6edc616ba0825051285ff41671ab7184f287b95d7828f40f9b8c300416ba9971042085ad41462c571044d8296c188eb5710eca973acc59e4c9f04fa87ef41679b571866482f6c2b3617fb44b8877d38ae30b5b04ed8c6043b2a0cc8ecb8e66c42e2599718f8d9e97411361d9519be625c618020b5d04fa87ef42c6a0b3d0420857f414623992ff38c30043d921f810b38879c42ae21637058b8235c15ae1ed7060c8232413b60bdb044d8566c130e17fb7538669c62b0a4a9af538c2d74196a43e904369dd643f7a1efd19b6649c62f9a16850f819d5cb84e37fb319b6609c63dc60832fe38c276d78e3089b2d5a771c683d64a5ace38c25b54961ec71860087b243e729e310fc085ec42ce21e7104b887c9c112e165705ab8775c3fae0a370b1ba21c4ae3e08d6c438c5ed5a96209970542825b54962b0c17c609127cfa3ec0b174d882c5d1b620c031ab0821ac18d60d330b9982a2c131687b10be6b59830f63f4a10ee685c8c1a461d85060c87d243bb60bdb0f4d8566c3eb615bb0ed882ec464e608790ecb85b442b220899066c85c14142a16f8c6d8d02dc179a1ed7060c87d2413b60bdb044d8566c188e17fb15849d36b3363ebc105c97a6c72962e2d105e685f352102b6815ec0bc3042e2a1d9760d8c5b242e260a1504b2824a575620b93391f8206c18361dc3069985ccc11d615eb04c58328c1a260cfd2c0f6eac62d921f1d0be185974bfde16e3240f958fc1a6617730475857ac19460b133f0f875e4195a0c6b0b2485ccc2c12166904858262c3fb20d04ea58c2615096194b18f42820b4f245a4b1858a9f47c441584b184b6b02c541620ad70be699adc6ac2086b0535834cc116615ab04f98882ca91da0b18b06a1cc381630ca50f9282c94162e1797042b857a5c5a2692f0678820b42c927a6f3b5787b143ccaa3c1176e61cc79a62dd310bcbbacc4190a1d96f598d127cfa3e220b7a5082f34105a1ed7419882c5c183267d3254d60cc72102fd415e98eda057b01dd318fcc85d943e8a53e1063c734c618062b09205b8311c148e164705e6820b411360a9b0f4d87b5c16b60c7b0bbd87eec11a22b9d0b7482a5418326d41058b8765c17720c8504129127d21020856cf18f3944110a0c85054287a14162a1615048aaaf443b9a0bcd0be687f343e4617cf6a188353c3e9e17a70f3b87b3c2d9e09cf056787a5c2e9e08cf066792a94fede7a7d31679def4f4ba62a106528253c2cdaa7d1059b750c63f9e0b5d0f89a3f441a5e082f0617af744d23e08d13bde8ae749b361795044a87a5416b6175b0f3c8226c153608270693829ec3df21df9062c8330ca5660b3cc7e8c2d743e261d8305c185e0c51de1d5ed3e8c33c43ac6692f176e82c4c2c92422f0f629e9bb57a3092f41e8859543ece0d5704fb85dbc153eae610bb6b8b4307a386d104b6bd7437ba30b952b5b77746100216c90610820842c921769368c7d746179ee5d10507bec447741e5d18fd38565d4da2d9d10b878307dd3a1d9d1f768855ddd3a316c938e38280c120635610435829ace2b20d330459903ec2b5609f33814835743e3a3b3ef768c33dc2fde0d4f065b83294183265470b779936c816da6d18ae7855ddc5a186d1bdcf99e7cdf3edf51065287c94164aff517da8b034519a209b70efbb8b46cd6e35612340821ac14d671590699822cc2b5609f3050d9d0e319a308010b8995c7c2e0616190f0c834643c6e0b770fbb8a7143cc65a9f05c98206c1836161b069985ccc2d661f8b0525877cce045c0d18eb685db4136dff518f0f875b52ea1df5184b6a5d4532a217ef060fbd5450ea1f751ab8f8597b6ea30d0f2b8f8317b2ea30b6f0f0f91a75a2a27782c3a8f6d45f6a30cf72b8f833bbb6a3ab510f1b95c7c136dab518abb95c7c3e9e66b706018d5848d0275212190821ac14d60d330459856ac13e6548f2bf199b04a79d8d51b94e99adbeaa31f894ca885b242e2615a50ed2833dc16de1dc9041482a4cdced99518400bb9443caa09550f0f91a7418ead15185e587f2c10560d330459832cc16d6081b0bf59bedc1a25ee518fe7855dcae3dce518b89b10042f6a839104ee85774134615a30ed182e8c2f4609930ac98285c106e1d9f0fef82b742d268f914a288329412da51db2dea8300c3b0a0c196a2882b7ca52a0b5f3f6d82eac11660beb048975146df760912ca28c21dc2bd2176d38b28244c180615eb05f5926f41a6608b3049985bcc18960bab15bb87615bf22708b3f6d82b7c16be162d3fb777e462d920b250ab79b49496a20928c7c8c7734179a17cd056f82d7c954a1d853fb79e974c59e5ea53d3e83294c54215af043b859b412261deb0b9982aac196a15f50678928d3072308010b64afc450122ae914f48a86442d0216290b0b8580416028e910ee682f342f9a082d0af387b9c954a1d853fb79e9f495220c670af485db4d25e449f0570990bb432308012bcfbd44413020c37784899c7b3d2316a70b8bbd4435d231f6706abbd4431d2308010b64aa2443e220891064882a442c5216170b0082c05f922096d0ec299adc18063561063585ccc13161dcb0b95a0a448cde15e6c148dc0843f4dfc918653857a42eda4cbb58609127c140609031ab097e7414d60ae1045987614a61e0a1b3685833c4cc8215e73d3e8319b5123579f7a889c63de1230ca50f928345c172e15e90bb69a4bcc36d8091840b85f5dea21)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6075042082d6c3eb61fc105188226c3d360a8704c38776c3d920b2d0b44876d4f1461f49066cb25a416260d130eb182b8c195e0a6d0af896fa392d308010af585fac1a660cb3049987c2c6b79a169864a856156b521fcf0fa7821bc3d12ba69783487d243ae2c6690657857c4acb68aa91bda87ac38cd30a65064c8758cbf75ba698b6487b2416ba1591055887d44b9668aa90eda8226c13b61f490eb89d02c12520a690af2832a42e2a1fdb041d8559415361e9b0b2d8591c3b420cd90f1c9de6c167a0d330b9e821ac10360b1b184782f74b0ead970f834c300413b61ddb044d87a6c3e361f5b349982103ff530c4105a8b94a56f519fa9868587c2c1a660cb304358206cfe3db7a9860087b2416ba1f136f5487704126a0bc172d4832243d12086f55b885c5418cab5a905d897a9416b6175b059e8226c15361e7d0bed8209c3c76563f0654831a5b2e21e1d24206d6a62b0a1fcf6e3887d3bcb531f130fa48276c2bb61ddb15c08226c15361e9b0f3e85f6c104e1e3b0fad958fccd82d971064a826543da68aa93e49831a3bd53e0a9042a83254132a15850fe787d3db8e2086f0f44a8aa51552089b04ed87d243ae21df106578758c14ca422f058962aa63d9217db059d832a4153a1631057468aa62d920b5d0f8982aa413e209290fa48579413b615db0eed85c5411360a9b0f4d82994188e0827042d878ec3eb60caf0be0831a43d620b590f0e82cf4f96a1e5306119e36bc15316c90f6482ec416b6175b0fad8226c15361e9b0bed8216c3c761ddb5e94832243d120d490654821bc2f820aa955b882264125217150632831a417da165d0f8eb65c5d782723f040d857641a660d0b33626f4a63d921f4904f8877c419520caf0534858c446426ceb0b3299c93ca5394c90400694a7f252c529b69da14a6122ae9d0fc94c7734179a1fcd0416bc8a43b1e0a4f0f2785a5c171e0d370bc787e3c1832be290b1a832d54b11be29f9b8a38a55c52088548a46b8a7f1827d1f7b14638a63b2a9148fb14c3004a8e216c90f8d9e9741136158504ed8223c96662cdd33ac82aa42d1e0a8f334d824a3e45316850f81ac305f1827d1f3c75bf9c55cc20c010f898588d93921e5f05cf85d7c2b6e0c1951e482e04196aafc92fd99eecc3d2a172504528226c18de0aaf2d59acf2556e2095104f885d6cf0a25b73054d8233c3c6a0bc10f1d829ec138e47b50bfc6bf26192a1d950ac298ccc105e08cf6e38831bc59ba1e8904ed8576c11360a9b05bd96acc10b65f5b04a8827c584e1b3c985d8820bc1aa2dc71046768f26196af5c90eca85614105e08cf6e38831bc59ba0bdb29399cccbeb93607529f99facc2e4a08a5063794ecc155eab71044d9e14416b608cf2727876c393930b5d416487e54183208190bf48b12c136e0c770edb974942fb61fdb2f529e97411360a9b315082d6c140e0b0755649f7a4146a1635059e9c1d42dfa0a310f66826341361aac9860082d74156a16b519b6821045da60bbd1f8587d34136182c9dd248597c136e179f0400830059a920b81062082d454192550b4a64c5c94114a086f0657aadc43ac617150589857ac2fd60d330659824cc18961f0b0ec09b7c4148a5848d064c7b243e260c9504ca876542b0a1fcf0fa7b71c410de1e894cb8b15c41992089b0aed8776c2fb60cbb0b3d82dec150e0987041382a6c3d36bb710596878ec3eb61f853b05877c419520c6905f6878742cba1e53068e85f8c3f59cd498600a45243b2a15850fe787d3db8e2086f0f44a65c58ae20cc904208226c3bb61db505189bc7c3d361f510fad87ac322930c0105ae87c4c63027a5d2a8582d6c10821725044d876d41462168905438261c3f8e78a305969d6d42f5a17fd05198204b74939d09794485b7d9f120a350b1ab4124465ee24904da87ad4f45de2498b6482d743bea336d0afe87bf43cfa563f6cb887b4d509217250452829bc2d5e09e50b8a9e1442cca0ccf04948ae7414d20b5b044d96ed350930c011fa0821042d12bc7112607412616ba1d950ac29e324185e0ccf059eb71c414de1e89166e87f8df8e1cf898600ba62417020b5105aea96243d6a838905fa8cdb410fa0bbd2879876542b0a378106178333c2d5edc71064c82994b03617150ef2b65c307131ec90afd82fec11361e9b0f8d8356c2fb61f5b3f0587ac43b2a093106949adcb4b1309f533b985fec3b2a159b35b982f6cb265e9898600bfa2413ea15fb0bfd88cbc1136159b0eca87c6c17b6547106647fa2618020b5d0f5a826d410821f1b0b4d8226c3d360cdb04ed857ec140e26df06038f904141a0bbd0ec687d4496664af30464822941811f28985ae87c4c196aa8890fd18218c107a0a3d5c44858d4cee643e9323a89b7c3b2a17fb04e78226c1a5e159b6e3887c6c2fb60bdb21b2875bb711375b53b398226c2bf674dad444c30042d92ab090b1abcdc414121689064492ccc10827a2f176982aa43e361e7d04948226cac7e0b5b6cb887ac43e3a0be50b68a9c262ed21ff30405834cc2e6608eb0af5831acfc3dab09860090fa4a22615fb0bfd876541136159b3c6491fcc3e360bdb5ab8966d415919d098b6487b2418ee1db7065ab98242c6a0b5133b990fa4192a15850afd877ec17f61737059b8226c15361e9b6e3887c6c2fb6085b0f1d87d6c116e760b065482aa4125215e50b8a829943e6e0bf10be09736c16b21e1d3e5a9a5d3cc131ec974f8b1fc41462d009044d87c6c14b617db06838311c104edc0921f49444c17f60c950f4d87d6c3d62760b0fa8832a3b8131ec905ae87c4c146a0b3d0f3e958fdb2e21ed30f29bc0243d62175b0fad82a6c3d361e3b05fd877d4c53e0ca906728c193e0131f5104c695c93a0130b5d05ad857ed34e21eb104fa877d4166e173704c687ef5b8e2336d045b857f42dfa0b890f668768513c21706e3f8c300416ba08410f8d8326c2d36099b3d2e8226c15361e9b0acd832543b2a158505ad858ec2bf61587041d87a1c2e6e0b3704fa877d4165adc713d17ba9c4116e15fd0f7e87624839a) (ReplayFast.packedGroup 6 0xd3155dc85a5c162e16850f819afac3eda08d6d5dcfb3a42f6aa8b9485cb22e4da7678eb5860be304fa3e0a950aca82e543f2a0c19040c85fa458961dcd05e6834dc3d6e0c770edb856dcba4a17db0fed820ec18765ea53d2e8226c15361e9b0acd82d6c19b608bb063d855ec140e178704638596c2ef61e7b043d8300416baff19065a822dd597216d10518b3b642e6e1e790420858d48c5e92b9059b9ca6c82420959059e87e143fc67aa4c95cc5b2416ba92396b9c82cf412525f5b0af282825e2721714d65cc2d74136208d105a88bb4c166e17f105c4876843c720b3d0b9b828d509b2462f6a6c87cdb51731f036f9c722e721726d3b0ee682f35c1724eeec85cc5a15be71e0b9b69d9e3ad6182f8c13e8fa7ce5be731f6d069b67ce71a321f6d0f5b831dd0e7215b6fb9cc2a2d2ee2168aeb9cc5c4c12caa43904498250ce29d8739e4ec8282537b28b397f8c822dc17121d89176962ce7b07216d10b18828c42e6ea9d9060085b2416ba0cb50ed6a04e4155209290af285c55e2720b370ac2903cd34e2486926cd9e97416b61e7904208226c69ca163504ac857d42bfa5d50f89cc55954272563f391f87c754e11a1398f6c8770da47181398f6482d74195270750bed820ec18821635044d87a6c16b615fb050385e1c2c8e9a71231782cdd24720b3d0f3e8b90cac7e16d96cb8877942f86d23991399de6b247316c905ae87a742e7a0bbd0bc682fb4123a165d04a9a90e41252308f0af287c741a6670290f6c9de6b487316c904e4825942e2a1de547a0760e63d620b5b0bad87d6c11360a9b0f4d87c6c2fb60d0706238216c2c0e0bfb0563aa7643d927585060087b2416ba1623065a856b4171215cd0420858d48c5e88190b7e821a4ff661e82cdecc30043d921f13057287c54192a1695047485c549b367a5d18c082d6c2eb608db044d82a6c2b3617db0413878ec14f61efb065487d4553b208153dcd8794c166e1e1d0532831a482ea1f36d4ecffc64116dc9d98b6487b2591b208d105a887d44166eced9776c82b94192a1715303a82594985deed9f174bdb64116dced98b18828c45da5f6d9c5548226c16b60cdb045d855ec2bf608c718c0826542e6e17f12e5987f0509b21f376a6c918bc146a175905628318c162615eb0ef5b25a41a6617330f6c821ac12d62e4305ee8590de241d4d985ae8588c6a4298d935f482b1309b316c963348299415e2625ccc6cd7d6c993efd810fbd7236618021ec9065abfc64116ec35978ac8311c148e16470f238251cbd4a089b054d87a6c2b360b9b064a8265416b6163b055d85dec2b0e083b0513825ec3d0e1d9b0f5882cb42c620a3106548210576e2cd990fc282fc418d1c3598600857ec3bf60bfb31678226c15361e9b064a826542b0a1f1b05438261c104e8aa90f1d87d6c166e0b2d66cc831a43d621d710518b19a5db31f159860085b2416ba1f134d4c82aa41252cc590f8a832542d2a081526cd9e97463020b5b0bad8236c11360a9b0acd8296c150e09870413878ec14f609270f7d82cb59b321e5306349ee6c3ae20b37633487cdc17e208415174828c416261da10631878e4da69cc59860082d753f321f750b1a828d4167a1e7d2f97958fc19b21e396cb885cdc10821de50be187c6c2d367a5d044d87a6c2b0a0b5b041d82cdc3d62779b16348b92b3f330c0105ae857d54b32089b0f8d82dec150e0987041397d6c165a0b3d05deb36642f1a69e50b038241c132a1585054d8566c2e6e0b370bad834ec2bca1eb1063485c5414620a6576ccc210417e21f36e6ccc7c4c17da1e1d0b2e8794c1a3a17e305366966618020b5d05ad858ec2af60a0718c0a69c43d6209950b9b82cdc146215e50b8a829942aca1f37534c82cf43cfa5f5b391f85dec3e3a0a9b0b2e8326c3fb60bed042082fc4b9b5a6998f6482d7410fa0bbd0bde91c4c15899a998f6482d754132089b0fcd82d6c140e31810f58832542c620a3106549c1d43fb60c410b1a82a6c2bea0abb0bbd97d6c167a0b390b9e9fecc177a1e250eb885e3415c60bed0689857ac3bd60d330b9987cac13960aab0696830d42d59a0998f6485f6c78ea8aa8ff8cc5b242e26ab710b8aa74642bd61deb069985ccc12661d730ec58312c10d6081b058d8252c12d6d971044987b8cd6d208010b64824a4611e79c90419961d43b02092305ee9914412c608350ede6746616260d1304b18598d94318d198600876542f2a08950f4a87db43d6e0c770adb98b3cbd4a7a5d18c082d6c2eb61f5b044d82a6c3d3616db0bed859ec16f60d0705438261c104e085b056d878ec14f61607067da7fa410820a310b5abc86545d20b1306898758c12c616630f9b83494116eca198f718278ce051f2198f64af06411a21f51059b832a4131217376e38822db783316c90f6482d742b5a0b890ac4857342d9a08b70552832a556e20c450554824a520320c690ba2a20643d1a0a3521cd9191b10330b5d0afa85e342dfa35e4c80cc2fb42cba1f1d6cb885cdcac7e0ad904f1962bb3fd30c010f6482d7417020b510b1aac7a59bd20d250fe287cdde7d2462f0ec4856b4ff660ca9059e831a42dfa1e1d25f47cfa63ae21ec905ae87c4c8c5e1ff16334876242b5a0869059b909dc19860bbd3571737a62d920b5d045b85e25e5d20cb50ad6829a42c62462f0ae6824a556e216fd0b8a82cf412ca0bbd0bfc82cdb63d3c6e90eb8b07a4154a0bf14554707a63d921f13069287cdc165a1ff16334832d41a520869059b909dc198608c30f299f2d4fe5dc6e98be0bcba41a4a1f85231782d74ff66336d0afe87bf41249f2e9845b82a9412b20b377174f71c42e6da2e98600821043f820a310b5ab25a419b278a2f674c30056ea2571f04db82e7c171e091f0b2f830642d0a1f03369dac305f1827d1f5bb887734179a179f7fd4bcda43b2a08950f4a85d2416927a5d18c08210416b6175b05188226c15360d0705438261c104e1e3b367587c4c3ea20c6905f6878742cba0b2d0f29834743b6a0a6d061985733e6d30c0150b49e9746302)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b90ae285e6419c209650f04824a39a4b16c93845825742d4615e3044e95da412d2261f29cf614963da68e250b8f830b41a62b6250fd787b8c1a2615eb05f585fac1a6608b306598206c17561db30f85925a5d44a0ce10adc82b64179d8e2585e682f0cdfc5b6258fc6832d50c4a16b76512ba894c8d18625860c87db43d12ab090b1abcdc3d44b1f894f42b2896196ab2250be182f3b644bbf45069987fcc11161e8b058dbfa150a8ade85053482f942cf20a790fd7820cc12f20ae364e287e54192a09950ecaa209416b61f5b044d87a6c3e360c4705fda0b13104b0c010f6487c4d738acbc50b68828c59db21705066c8789416f6177b047d8226c15360b9b05038326c3fb61687061382e1c10820ca905968794c2c6a1e1d0536823342b19cbc58f6482d743d620b510fa88bb4c1952a0990fed820ec11360a9b0f4d8336c1176157b0afd8231c2cb6177b0f3d8591c2fe21da10512878e5858a1f84dce2c282417121769176985b443d61c9c5af529e974c59e82c518c09c164152a159505ca820642fb61fdb041d8226c15361e9b066d822ec2af608c70bbd879edb58a0a0905c485da45da616d104d876b1616baf5450512833643f0a17050b68826c416a22ed30bf8878e5858bd4d93ecd60b1618021ec905ae87c4c16b6175b044d82a6c14b617db0413878ec3af616071625832a43ca61f5106728787418d21d716334822bc1a4a0bf10420828c417121da10f1c82cf4146aa6990afa6fd162e261773068587d2c2b56156b0475857ac2cba0ca3068982c4c17da0cad042182d0c15c61dd30f718318c3ac6fb790b8a87ebc115e0a09063282de41a4a1eb9066cb9515ea8a0b5b0bad8226c15360b7b3a9a9191bea8b3181382c82a54856a1fdaf2a2c2154192a42b52323615162d921ec90fd98782c3d160b1b6f4287ebdfd0a0a6905f2820cc15c6aa450fca83254179e59c1048285b442cd20cd9532287ac43ea22ed3065482e243fb6a3850ed0699163d921f1305ad8226c3e3617db0413a61158709aa458f6487c4cf4bae84505f6859743b560bab0bd587eac2e6608b3065985acc3ad6170b0b7585b2c1946171505a182de43d7208392ce0b4e1416b6089b0bed8209d308b7c9306547a116180216c90f6482f3cb38209050b68859a419b2d38505ad85d6c11b6c385044d82a6c2b361f15044a82a542d2a17db0bdd8209c3c760a7b0f7d832a43ea27b9b063485d3c3ae2c669045782fc410820b893c5174e16e0b2c6850feda8e161536165ae1c2c30043d921f1305ad85d6c11360a9b0bed82dec104e1e3b1625832a43ca61f510672831a43ae2fb790fb9823cc2e6608b3055582bac135a0ca306318758c10864647045785e5417e25174ff42d41ac89723400ef42c279504e19e858b89826743e3a15d30689857ac3bd60d330b998d00415566e7ce342c5b443fa217d104d885794120a2ed3066c82e243b418a85840085c4df10a16190f0c8246414ee16850f8199b141a161f0b0699832cc3d16081b0bf5825b41a260b130b3182e4c13a61dd30482855dbf10b08010b64b5be419021f110448832443e4e1f67040b8585c2c020b010fe48769cf73e16850f8185ed4d1ee1dcd05e685f34105a15e70f73ac4142dd215e90f0a8345418ba085d06539127dee720ce16682ae4143eda0cb55584858d5e6e291490f44856142cce1fa70bd387b8c15b21f79064c9cabb9a0b16630589857ac3bd60d330b9987cac13960aab048d989dd86c1b9058b899c8fc1726081b06998342c2bd6d4f90adc6c41612dab0c17b9cb11e50209a1058ee187b641a0981058b89b27e52c0a08eb0575834cc1166086b040d82facd19e430b0689658162e26c2050435831ac14d60d330b99822cc2bd60b73050d8344c16269d190b3185c241726fb790ae9b0d03840b17135ffca2015080ab40505c993fa410360ca30699929dca85db4058ff68598c2cba68cf044e822cc135584058bae8258ce47e68cf0ff6822cc2cba09ab044e620162e26089360028258cd19e08b30ac5b5fe3800b0bdd225f8270c1945bff9f4fc82f7557f297f90b718344c2bd60d330f45b5fe6b3821fa6cbfcc5c4cb7de0b93060d8286c2e6608b30f559a33c113ac340d5fcc5c4c2c9209496334a97e4fc3e15eb0ef5834cc2e661d730ec587cac13960aab0b8482e141a5abe810aec96a7c135a16ad05a982e4b4bf3081b060d834cc2e6615eb05b9a74642e11e9f98b4c8590c19f1c9f98653830643eda0cb55584858d5e6e28e2948a485a2419121e890ac28bb4c2cce1fa70bd3bc1a483d66759063375be6100216c95dbc85ec43f62087106388355c2fae0c37054b97a7c2d0a1f0304b6b11e5f6f20d17487c85ba41a2a1f6d4a7c7f3e615d608b30b8582fac3b7215b905898344c137a0cfd21e4753e619fa0d12ca7cd9adc5dba5d930ee682f342f9a0b970b6b8335cceb20cb504edaac24113616357804bc1a321f36d3b0ee682f342f9a16d7066b830643eda0cb55584858d5e6e28e29259983224a8161f510f4bbc1a58cd2675905cb7ede62bd21648ddbce71c5ef72176d4a58af5e4ae3e0b8f0f8185a15a6f39fb93e8fb11e546f308b30575a0de61436e0792c2e6f5e6100216c90bdab3ee4da76b0c17c609127cfa3e0bcd0be6b11e5df72ce7904e4a05e521021f7104a485924184217090eb982dcc1a6617330475857ac18d60c1b3f0f605e73f7208b304d582bac1436d079703c8e33b9cf316c90494b19e53f7208b305758286dc0f27b50e33ce42050662b681786085c5594f2081b0699b31e394f308010b89a21e417267d190f8e8597568f21d8104a0b31e41a66086b058d961d4cb5e4a3ee63cc792c16cac1b106476d1e62c12ddd10b248302c195a4aaee23cc5dcc11e60af30699822cc2d66086b040d82badbf7188798499834cc11d6e078e83cc5b24139241b8f03cc24cc15660d330b59857ac3cd67e1eefdcc7facfc3d9fb98f999c5b3df731f0357dcf44057a61cfb9864285a14191df7b984b6b9ee42f9ad661335b79ee74a52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d58bdba035305ab5b83059199adb79ab085f4e6a77356110666b6ce6ac200501aac5290f2a82d541a020881046e85b742b1e1685606a8787c3e06cea550b082e8591aa09110b5b723562e265b8324de8344c13a60b93040d9a1dc2c35c0d5fbaa85c4b01ab1f3965aaba8555eaa9f55b35bb5985e941af55c7aa9ba2cedbd8f5586888787beeab6e8b3bc182f2c3f960d3304598206c17560aeb04ae835743d4616a305e99f80396ab0c85048aba855d3a20d117fa864d5610021581050c858643c32091904d385c5c15ee1f010f6e9e3ed1aabb95552aa829dd732a0ba10f81965d34aabb9953f9a82c443ada1df6dcaae855414eeb99505d0927641a227a9d2dc1877dcd2baa16128ef785561a22b994d0aac5b243e721685592a87f343beeb99505d0824443c6e4e7d068585c2c3e160d330459832cc2de61e8b0b558332c17560cf30f24b41e412521e690b34b1f8364ab1f034e2a7495612ce0c5705b78207c3d1e168547ca9c04378ab156d352e9ad4338ab5b350f5c7b1562e2684550435831ac14d60d330b99822cc1516098b050da965308ab17131c79a8154142a1de5482a8250c2c860b9338148306c4b9aa104c82ac2be44eb29d94d02ae84e417bae9f9054585a2c1a661733040d8232c19d68394c7cac7d2c19960d330459821ac71e69fb8d3cac2fd43bea0a3524377ee562ada6a5d4fdc822cc13e6174b04d58286d48caed957ccab4053272b5e7d049478e562adaa3958f3594bacfc7183958b8985c5542721565232d67656c2b60ca2f6cac5b242e26a4650b2e87f4c16d217e4eacaf40542cba33731c7969656b3825e0b05c9616561a866848fccac2794aed1b9958f6487c4dd42a08ed04f6857b43bda17e70aeb82f5c2c1e1def064f85a7c13be0bdf0bef8214df52a0c850b176ba56ae3e085ee74ac30042d7609bb044d87a6c3e361f5b0ed882ec414624324fd4aee25418061f031ab08280c120617030627821ac14d6085f0699822cc136615ab04f98882dd92a166d0fb6b9253d92b096d724a83295692a4adb7a506d256179a08df0ec29c493c92b17b74a589d83c179a17cd57dc6e257c22a0c4f558a825b5496244db224f932ec2abe1dcd05e687f34105a08df042f876158e2a83314840a3a043cde0cb538928ac24148e720b054d82e242b0e17ace38ac5edc194a0c191764876c414620cb525f96ac562cdaa4b1226dac304893e7d1f623cbe30499760bcd0fe6820b410be9615588a820042d9217134198a42056d02f0c10b8aa445481ea0b6504a4bede41392cda50610a97e42e120b930eb98574ce85db1158f25a5dc412959115e0d8858bbc22b1f3904b6a92c489b6b0c13e8fb11e5f1826beb369d8217c179a08df730aa98552c2b1f6d0bdb798578c2aa615d1bca7ee38c2b17b7060cbfc64196a1e6f0b92927cbd42b16c90b89bb1c5c1ca0ced057685bb43b260be704eb8775c141e089f054f87b7c2bbe1ddf05e4830a4109e6f9f0b4287c0c2f6aa0150ee685f3412be096d680a82edd5fca1e150b2e856ac1a66086b7b72b9793a02b15e94fdc8b9cc2cb9a015c00aaff94176d80158af485db4da75bfe58fc4abf943c2a096d369d6bf961a62cde50b92822942cde1eaf04b6a1f9412be17cd438861f962c1a1d630589857ac3bd617eb069985ccc1966086b04258272c15561db30f85bdb943d5a0aad24da834542de26d4f563287ae39bcb86e50fb6a5c443c5a096d42f2b97962cde66b705e6ac3930bcbf6e5068ab9b942bd61deb0bf5834cc2e660cb3049985bcc11161d8b062585a2c10960aab0f85b4394170a1d6339f587ab444021d71205a7db962cba0bab045982fadcdcb0d1305898278c87f586e58435831ac14d6166b0f35834cc2e6608b3065985acc1a160a8b0fc5832ac2b560a4b04f98322c2f160ab366728345412da165ce672f6394170a73eb110085615ce22095f0fb6952643ae2096d0eb187ab3b1cb97110f16b43942cdeb0e505e6825b414b9b0e5f23287d7ba1cb77eb056c828bbc1cb16c90b89ae1943d4a09a50ad28259c18ae1657067b82dbc2ede17ef040f8307c3b921e8f7da885a143e0617b53ab6832dda6ca8b650b7785f34d1ed8b65f632878b526ca09eee9b2c20b4a5599365860cb25942e4a08a505d785cbd2acad5650af585fac1a660cb304998312c3e16ee64eab2c25b4c76d95658400821ac18d61e6b069985ccc2d660d0b0fc58292c156663f0e4b2c25b4cd6eae650435831ac3cd60d330b9985acc1a160a4b0559b9194175eee659d719dfab5ccb7c270af5877ac17d617eb069985ccc11660cb304998312c10960ccb0f859c04410ba826506228bb743ac64cc90b788353cdbe21585364e82ebb04cb1f6d1039879f417ba09636ce07b196179a68f6d632c200411720a210aec8338417ba1641260779196196a8624d232c5b24a5b61712c232d331417b9f865b5759ca4b70cb171346d2827742bba09a30ad18768c2f460a17041b828dc3b3e1fdf0b498593c2d0a1f030f09857ac17d61feb0699822cc2d6609330b798312c2d560bab05798882c85d65bd50ee682f342f9a0adf05afbb69412da585d043b830643eda0cb54312aac242ade1635226482825e6e1eda59390822759b4b096d225c6369610028a850b2a8795416aa1ddd0bb38255c16ae1e9f0acf83404110208dd0b6e8563c2d0a1f0367528787c3f9a1d6d3bc182f2c3f960d33045985bcc10360bab1105925a39d4b17b504b6b4a941a3e17cd2accbca9563c217130f74827a4441671411a0094b8c1a667a9f0af59aa93e54bc1e126f08882ba54b17130b06a22943dd209e90af48882c680216b70ef9834cc3c5a16b30475857ac2c360d130589ae2942e3e0bcd26f08354c3d45b8a58b898598c17261ee3065aa18943f5d88a5f0528598c3fda0b13202982ab3c14b1713429282e4c10360c1b050d8586c1a661733045985acc13660a0b068587d2c2b5608eb0af58292c3d5609eb05c5877cc1a260b130eb182e159a4a082d0af182f3c2d9216e5056c85c54cd8a) (ReplayFast.packedGroup 6 0xee8d8b8a8597415ca7d94c746c56ac17560d330459824cc10d6170b5b8671a362d920929336c85bcc13e60d3304598342c3e660a6b5b867ca363bee1fcd7f7a74a363dd209e90af4bf234176e828dd646afad3f91bcc8d05b78207c196efb515646c24457329cc8dcc4685c4c2b461da3050b820dc4e4216f30699857ad732a1e130f819ef63311b16c95cca82e853e1a09110f089ee7ccf3e09290b79834cc1a164e7d7d9a87f3418ba5c3ecf86f79d43c6e0ca7068b85addee1b0c5d52586dc36174215b90edcab4343f9da70d8b2a87d9c1aae09f70bb782a7c3b3eb30d0af482c543d6ecbd578fa6cc3773eaf1f56deaae65417420d110ec7bf4363e06850cde86c5614c751dd0d854e858c43b124334d686c20042db21ed942327d436f93616997dca82f742e2a1f7d6286c2de41945850d840085db53f72c4797e7ca7ea4116609490f24856e43b720a1b0fa082c85c0f21d80e086c300416ba0a19058c85c643e321ea70ad387c5c192e16f70afb8243c187a163d53fa859ddc81af9f50bda87c0d681ab7f5049b830643eda9271384982f34181e096d3e8fac305f18216237f8c823dc59ba0bdb0acd85fec2d8e1e8328a26d036174269eb4806824dbc81b1d9505ca87a550bea082d0ee682f342f9a0c0f0ffbaffd4174269eb049bb40363e06900d8bb6bf3e4fa3ec4794fdc822cd06f1bff5ebfa825dc3e06b7f5049b85c9411eedc710ebb6dfd62edad378ebfac7b24e5360d292d4d69fd63e72f9f50bdaa4fd4194a1f255f9a824dc2eeec5d54a589127c179a17cd419864fd63d927f610ec285ee42d7609bb044d87a6c2fb61f5b1625a17d43b9a0bcd0be6876c4181e1ff70b189802c195185f584b6b1753f3eb571f05fb6e7d6190a16850ebb8219d93e9a9f5ab8f85b9b93ebb99505d0a01d3e3eb091f0fe6b20d3a3eb571f0577647d6f936e1f58ab6a8e5471e5c1f58600830644a91fef58b53833dd26a9def58f6487ce59dea1f295cca73bd63d921f135cca85a94174a17a50fd28559c14ae0af70fb782fbc2e521f930629a3dd4179a17cd0fe6820b42bde1eef057787615f9ea82f586428773bf9eb16230f4eb9ad509eaadd505fdb0f543d36f8c10b7d85c9c2eda1e33055b8306414a984f58b1187a75cd6a0a8315848311c11360cdb0abd82bec2f8e0b270f198295418320ab70bb69127c19c683314fbac7cbc118a0cc5052c85fc31eeb096d7bbae14a53ea9b7758400a6dd42d0217110573bedd42d0abb74fdbaf6dd576ebe1550ed376dd63e726d3acdbac5b25caea1f390b42b20d59aeac5290be4986dc2ee608f30699822cc2d56086b040d82eac15d638f33175735d7cd6a08e704ab82d5c193e159f4e6a795d772ea08e704ab8327d01aa158edcbaf25d50a5208a7054bb85543eadc975f8ba8229d3ea9f175840085b25fceacdd50fd8821c41a2ec4797dbc7f9d6152ec528df3ac5ed5ace9de758af482c54194e1eb70f1b832dc176e09377d9a759d7a8ea1e6d453aaa9d588ea0d370ac7829dc152e1da70f47a354354eb0a190afb95c7b14eb1685413a828643d4e1f170b7b857ddf0ca0936c13aef1d416dec0d4de3ac2005b9aa16190f0c824642d4e09a70b8b833ddde69d47585078227ce072ff3505db711d63cdab87505b7bed4370eb0801543a82a042d02571ed43af9ad526aa571f0b2a8239c12ae0b57064f8567d96aacf34c03af5ad42f6a1fcd43dab4ed414321ea70f8b85bdc2bee1e0f0f87859dd0a521e1105b6824db0f6b16a50ab38295c15ee1f6f05f78287c131e85290f0882db4156dd3b5ef5a878451b6a83b505efae6d3076bb9b5047685f9c2bae160f0ef78327df36a17b6c6dac5c44114e09a70eb38239c3fce1e17055382db50a51f9b585b6b4b53736b17136068afad5c36a15a30ed18564c142e0837043b926f41225e1b5bdcf99e7d2ea2fb5149aaa03537d6b15df37cf77ad62b1e0a77054b8769c109e164f0f47879b58a51d6b58647834443f9de6b585ae87c4c3c7a093d069e8760c170617830fc18294c2ca60817060b85f5c3fae0d0f0bf787a7c3dbe1fdf0fee85e4d096a1dcd05e685f343f9a20c7066f8757c18be08850b428d12c1a220a4ec25aec2d42d0a0b1542948293d732a1e11068887edc16da0c5ed85afecd4ae3e0c5f5ccaa7d542eda09110fdb7fcd616da66b6df9ac32942eda0936cf9ac22ccf425ef358f8087b751aa9cf35cb9aadcd5f66a9cd4db9ac7f35c2aa1e1ecb9ae9cd42ada16b6d39aee6543ada0b110f0f7ecd6100216e90f74827a42bd2c33504738255c3ede0d01044085add732a0ba11ed070cd73c6aa535052b8882c2de609f30ef9834cc116616b30475829ac2c3638f321498773b4a6b8135110585bcc13e61df30699822cc2d660d0b0475829ac2c3638f30f5190a4cdc260ba10433ae653026b08a7068bae65412225e9ecf1af18d42f6208a7052b8575c2fae0c37054b8345c194a671f274f718d6441616f304f9877cc1a6608b30b59823ac14d6161b621a82d9c3cae1fef0b0f8263c156e0ca50ec287845496273c11ab0b0f842cda1d6d0af78d02c3dde0aef05a78bb2534e1c435ab8fba0d4d2b2b9951ab090a4c10cde83585539d2e57329c8358b2a8339c1aae1757047785a7d2faa15e9110585bcc13e61df30699822cc2d6608eb05358586cbcee38f3214985f3b2fab9f5545eaa6f5416da67dd0f5b82e84b8f5dbd5e5ea87adb37ab156d0f5b8247d97ab0911573062f563b1ea3d50fc4879b4123e0b11573068f562ada1eb6e1ead8514821e4ccf0ee785ebc169eedd5a70587cbb5bab0c2d53ca73757732ad5d5046b8247dc5a9d5d58588a9755c5a2c2d4d2eaf8b44154dc5d5860082d74163217190ad38325c3dee090f756a9b4ecae3e0bf70ec2b8b44126e0ca5060c85ee42d7609bb0add8226c3d36159b0bed87d6c17b696d50fb688d032dab1e2d0b1687fdce4320c0f39f093a3d0b2a79e30ebb7ab561742b2d50b3bbe194f2ba6f58d96ad5c7cfec1d2d5e294a0b5585a9e2d5862f8597d79a9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6b50aba96fcbc03be6b565f682e9c3b0a0ca523e982d6c2eb61f5b1a408226c15361e9b06838311c2c0e09bb043ca41b416bae6b50ee682f342f9a1de75ef68279b97db1f037ef6878b43d621f5b0f4d82fecd9760bcd3a6d8779bfbdb44db04f36f7b75bda0b3d055a82ff43d99aded85ae828d418fa1d8cfaf6e57b42eae169f5386657b62e26aced04ee857742b460ba304c98564c142e0837051b82f7db9da0d316b76857a4441608770b79827cc1a6608b30f99ae6541742daed3dec8244414be1fcd0f3691873addbcaed056fa1eb416be17cd2deaae655e5dadaed843b9ef6412220883052f72bb6179ae2ed2dea7cbb725da1f3938689aa7325dbbc550b2778bb7f9da0a5f70aa87c0c2c9dfced8bda8220cf1bddced864285a14162ac9f4d676ff9b58f5a9d6d0ee682f342f9a1fcd0416aadb5c1da836d7476aa3b42baef0ed0bdb7a3b62cae8b6cd476ec3b42f620b177876c57a5fed9b0ede9b6bfdb42bd2e36cf076c7c9c2fce15e75dd687b9bfedbb99505d0bddb417ae0c9f0bdbaedb5fa1a0c4efbb6f9db416ae0d1f6dd685c7bcedb876d7e8682c5dc6d9876dedb698a0576db0d1161b676db63f1e178f0b4baeeb356db08970b07bd1b316db1def04f7aeeb42dddd36d866ba1eb42dade36d8edbaeeb42b6dc36d842fa5eb306db08ed0eeb87d7d775a095eceb6f79d5d31a896d7cb682f9c13ae089f0fcf8ee84176ee15505d5a7cd4109df96d8b6485c4d92da1ea504d282dbcd2edc96d84b6addd312db08010ac0858643c3209190b5385c5c19ee0a0f779a7f9b63f12ba6d0bd887c9c112e165705ab8775d8f5ae66d0fe6ab23411ade66dfd9aae655eeea09110eb68235b74dbb99505d0a29b4190a1685058aa01d314db08015236856042c321e19048c85a9c2e2e0cf705078583c3e021edd7a36a35543dd209e94c467d1b6179a17cd04168203d0f5a17f6d236f81b42ece0b6f044f8327de0da0bcd0be6820b42e3e87ad068f7c1b7f66acd750eb69ab2320db096d4faa781b61a62828d048887845f6a27b9f33cf95c7d5d2a0b8f0f81a9eb43b9a0bcd0be6a5eb62f3edbad05cf69eb7f66a5572e3d6c2c5573e987ad8fc6828b5775b160d6dd6f4a35732a0ba179c6b55342f6a0d11048883044d1621de10f8d8326c2d36099b0ecd8226c15361e9b0acd82e6c16b6163b045d831ec2af615fb050387b6c2e760abb0ac3820ec3f760a2704bd87a1c128e2c4b4156b06b4176e0ca70b5bb72b3835b16c90b8985db5ad5a0ced057682f9c13ae0a0f044f8577dab2a084eeb56c20050d5a9cad05408285df55986ad8bb3accb3f55b08010b64b9ad5395a1f110448832443b4eb98d0f81bf3e53f521db9044cbbcb5b31982ad867b832dc2edad254ee56c25b5395b08010b89a22b42bba15a30ed1820dc2c9e0877048987c0c2bd617eb0ff5834cc196616b3049987c2c15e66054c456f9ad5ae5aa72d0f1b9d2e43e06fcf94fd4876e42b720899479685615de5b08d176c685d94cc318f2d859b82a650b1a1736eb96c20043d02c4792e5d69cb7d65a0a77623c9f47cfa32db2d8f998c82d10f1eb2d8400b40342c321e19048ca8553665b0801735a8795412aa0b550eee8255c16de099f0680822042dba158f0b5b87c0c2eda9cd52a6c82cb4115e173f6096834943f5e0bcf0b6485b9415b215b9068582c2c1a6617330b799bfac15561e0949ca704b63d921713735abc8b42b0a08d131d485d943cf216d10b18a3f34f0321ef90654834cc3da60899055487bac10360b930edc9a66ca6f663e90f857c8b63d92174f5ae685bd411ea0b750f9f824fc1a7e0bff05e7857fc3dfe0aff047f85dfc16fe157f0b3fb8f342d8add0d06548bb4c15521f6547e6834cc3dd6a02d047982bcc116616b305d587faca6f687ccd016c7c4dcd6a09490f24875c4141235730f0e8794c2fc67f2ec7e6c5dcc1a1615eb04a4876e4d4261d71044c895eb0f9b1713040d8c23c1726165d0be182fb418d2178d0eb88210c12926a33065178f363f5e0845049c82b642c7e15b905df8342c3f7e0d33063f8762c170a1e3edae6f67343f5e48d905e782b8c2dca0ad906898a264c95dd9cd8f64b9ad42d8a0bcf67668332c2d9608b30b59823cc3f56dd0d065a825243c920ca91769875c41412cd991ab973b363d92f2cd0ad582eaca0d60d330459829a42de608f305f5832a52e9a0949350987d946a421d7112bd7cb362d921ec905aeb9ad5019a974d067a85dd5ba1a0ca9176982aa43ecaa699049482cf42bca1efd043682eb414120d1d0f24859742ee608f3067982fb41a6608b3065985e343fe60aeb0f858210c2ed215b905028328b019b16c90b7987bcc1a6617330bb9857ac16e609490f249a84d149a1708cba6c5b243d92e6b56e86832d419521ef505549e8bc12521fe30af2821b4175a17150504834743c9217730479833cc1a6608b3065987fcc15d61f0b0bb4876e42b720a056286755377d6ab94d05b78267c3c3e1fcd0eb6b0353729b16c90f64b09343e7252d90f089e37c3e360c9b0b4db0344cf3e7b9f7946bed45d31a80d5044d82a6c3d367d1f623cac305f182428105ad85cec107609490f248b12c1412f24d065482aa4125254b92817a293612d2c340f926c5b2414d216310494b26349172ee8ce126e7134142e0a5f0b278220c85d59c4db3cf9ee7de51afb515a2695c7c171db44d8f819e574b2ea850d04db83064beb2e18d474687c6c1936169b044d82a6c3d360c7b0b9d820ec3f76096d3e8fbf3e53f521db90adc8226410021ec9735abfc6410dedd0d065482aa58d1a1e790fe7aa6343db216d90b8a958fc18cae079235a8760415321f4ef9c6c268c2c2e0c370b878307c2b3e1ddf7ba88344412221e4f7e86831dbdb1be6b506089a2c43bc21f1b044d82d6cbb35958df1ca9b86c3b72f50d0adc616362db21ed917216e6362b0ad98d8bd3bb1543f4de98d8fe6af9d3531b15e50fe7726363d920aa904b2832a43e9e16315e86786363e960ccb0699822cc1266086b0b858e3cd6e19) (ReplayFast.packedGroup 5 0x166d7bba76777d63a16a50ab38295c15ee1f6f05f78287c3e067092c8eefac7416ce1e570f7b823bc3b9a0bcd0be6857bc3ddea25d04c7aa37417420911345882adc3e36089b063d855b5d63a16a50ab38295c15ee1f6f05f78287dc3eaeb1d0ab38295c15ee1f6f4fdc822cc19960aeb0f6487c4dd63a16a505d2821942ace0a57057b87dbc17de0a1f4ac69b86c169e1db90ac28234411321ef8d46ee2d741806c15d758e82adc1832096d0fb6b9ad5d63a16a50ab382d9c14ae1e57057b87bdc3ede08ef05f78287c2c3ef8c158609f47dfe320cb50bd78b3743d1209db044d87c6c188eb570c5aefac7542ba1f950ac282d3c3b9ea95d055b87db5cd6aeb1d05b38795c15ee1ef70fb7823bc143e161f53ca857ec2ff6089b0acd87c6c17b65959166e87cbc83d617aed4aefac742d4a1567052b82bdc3ede0bef050fa47d342bbda5d60aec55b5d63a16a50ab38295c15ee1f6f05f78287dc72a38f3758e85a942ace0a57057b87dbc17de0a1f6d96a0873b4bbeb1d05b38795c3dee08ef055b830657e3a089b0f8d87db583e9a25df35abac7416ce1e57057b87bdc3ede08ef050f8587c3e721d850688b7bd42cdaff9d0601a2174156e0c192d508d584169e1dcf04358f3cdf139885df58e85a942ace0a57057b87dbc17de0a1f224fabee3ff3be6b5758e85a9415ee1ef70fb7823bc17de0a1f0b0fa02743f12f59d158482a0c188e089b224f8336c2af617c70f6487c4dd63a16a505d287e942ace0a570f2b82bdc3ede0bef050f8587c2e521f934840bf50419c69f74facec30043d921f13735abac742d4a0ba504328559c16ce0a570f2b82bdc3dee1f6f047782fbc143e161f634e82d3c864208d13e61912843df209b1042c87e6414623d65042087c6c11366a2f051c85ebc893e9080e34efac742d4a0af70fb782fbc143e7d1f7c609127d61821dcf0b64bac742d4a1567052b82bdc3ede0bef050fb32742e2a15e56b9c824a3993beb1d0b528559c14ae0af70fb782fbc143e15654840b06c3f13be6b5758e82d9c3cae1ef704778587d9d2abf1d044d87c6c188e6845332ebb7542f5d809df58e87db4156dbf1d8f6487c4c2c461e9d758e82e942f4a1f9306299bbcbae3beb1d0b528559c14ae0af70f7b87dbc11de0bef050fb7873d63bc31d050c87a9c3e2e16f70afb8783c3e1ec7ad4e38b0433863b0c010f64bd7b42f0217110b4887a44132208a904538269c3ace08e70ff38785c122e0b2963d6834c5023a0ba1588e824441a220aa705d3857a5fa19b11d8b7387f35f66a795d6b3a87844174d811def0eaa7d42f6aae1cef0ec5ba42bd2f70d619a6b877f83a1f890bb6addd4893edb2d0ee682f342f9afa1d0f81a0873f43b0ba70ec2826c416b61f5b044d87a6c188e09bb735aa0cc521020a670f33a3a04d2b5821d9c67a1433f83b1f130f4e82a9c1832e01d06019b2ec3b9a0bcd0be687ac43bce09e705ad85d6c11360a9b06838311c2c0e1f87580e856343b1a0ad3048e6c07616ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x176d224fbddd529620bcd4840780f63e06c15d758e82adc2e4a17af758e85a942ace0a57057b87dbc17de0a1f4938aef74179a096d7c60ac304fa3eff18ddeefac742d4a0a57057b87dbc17de0a1f36877cf77d63a0af70fb78287dae3ad1f50bda834c5d63a16a50ab382d9c14ae0af70f7b87dbc11de0bef050f8587d23bad9dd04c783445bdea) (ReplayFast.packedGroup 1 0x3ac7505eaeb1d0b528559c14ae0af70f7b87dbc11de0bef050fbcf75bc3aeb1d0b528559c14ae0af70fb782fbc143ed1f50bdab80f4131e0ca5059282adc2f5e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124)) (b28 : f 28 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [56, 65, 85, 86, 97, 99, 106, 113, 121, 128, 145, 174, 193, 212, 215, 248] := by
    by_contra hno
    have : (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 56 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h56, h65, h85, h86, h97, h99, h106, h113, h121, h128, h145, h174, h193, h212, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b28 b32 b42 b43 b48 b49 b53 b56 b60 b64 b72 b87 b96 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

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
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
