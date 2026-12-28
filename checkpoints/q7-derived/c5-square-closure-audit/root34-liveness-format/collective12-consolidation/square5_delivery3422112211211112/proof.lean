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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 745539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210971) (leaf 4210947)))) (.fork (.fork (leaf 26) (.fork (leaf 2) (leaf 11543470124))) (.fork (leaf 11543207980) (.fork (leaf 4292891) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4276483) (leaf 11275034664)) (.fork (leaf 11274838056) (.fork (leaf 11274772520) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 85221614641283) (leaf 154))) (.fork (leaf 130) (.fork (leaf 1193447346517305449837751713954) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 4473257) (leaf 4407779)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4432411) (leaf 4489617))) (.fork (leaf 4424081) (.fork (leaf 226) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 1015176725534081272640691126410) (leaf 955748349207967563039883952259))) (.fork (leaf 112710479126669) (.fork (leaf 112709673787525) (leaf 113810124972175)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 120900256599719085723451528) (leaf 120900256599719085723467912))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 125907840311429) (leaf 4440453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4456857)) (.fork (leaf 4424089) (.fork (leaf 129966536164050399005032590) (leaf 96216999387271)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 128759233702948603344208010) (leaf 4407727))) (.fork (leaf 4407723) (.fork (leaf 4407683) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 83022725570691)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 123318403422882320981606536) (leaf 4522393)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4506025) (leaf 99135754491495030974873608))) (.fork (leaf 62129453998121) (.fork (leaf 62128917192777) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 114912724066449)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 62129722466349) (leaf 62128917192781)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 4473289) (leaf 137826103698209809360273544))) (.fork (leaf 109411541508227) (.fork (leaf 109411004637315) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 87420906365063) (leaf 108311895646339))) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 4227401)))) (.fork (.fork (leaf 4235779) (.fork (leaf 13422362691) (leaf 548923))) (.fork (leaf 54430590853123) (.fork (leaf 54430456635395) (leaf 126945623549545180858433668)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 13422362683)) (.fork (leaf 13422518344) (.fork (leaf 8255332411) (leaf 8255332443)))) (.fork (.fork (leaf 122) (.fork (leaf 89464347826477860678582280) (leaf 61029808365607))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 89464347826477860678565896) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 4358499)) (.fork (leaf 4227441) (.fork (leaf 4227369) (leaf 4366867)))) (.fork (.fork (leaf 4342019) (.fork (leaf 62126769446953) (leaf 110511187435657))) (.fork (leaf 92919001391241) (.fork (leaf 106390194929471084095471648) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 12080078900)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 99517413531813) (leaf 1351717)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 86321931657349) (leaf 4407707))) (.fork (leaf 4424105) (.fork (leaf 12214296630) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 1368103) (leaf 96217938927759))) (.fork (leaf 66528037642341) (.fork (leaf 66528037642343) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 13690830907) (leaf 1155085))) (.fork (leaf 114912858316945) (.fork (leaf 90671650296583557193433100) (leaf 62126769446957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 78582687194285503361908741)) (.fork (leaf 96218610196615) (.fork (leaf 113811198713999) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 66528037642313) (leaf 4243757))) (.fork (leaf 4243717) (.fork (leaf 4268551) (leaf 4260169))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 46734143692805) (leaf 1876069))) (.fork (leaf 62129856897103) (.fork (leaf 13825065019) (leaf 127005338443943)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4211043) (leaf 4276553))) (.fork (leaf 62129722662989) (.fork (leaf 93696104730988573316399126) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 4210999)) (.fork (leaf 4210967) (.fork (leaf 102762974708232082422267924) (leaf 11545744547843)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 102158438020456222074355730) (leaf 4243797))) (.fork (leaf 4211027) (.fork (leaf 128108608430249) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 55531042054213) (leaf 99135754527527676485877768))) (.fork (leaf 62128917192783) (.fork (leaf 1712209) (leaf 4555235)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4538755) (leaf 62129722662957))) (.fork (leaf 112711552868493) (.fork (leaf 140244250521373594172883144) (leaf 1695823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 1974385)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 4489681) (leaf 4243789)))) (.fork (.fork (leaf 4211019) (.fork (leaf 1646665) (leaf 59930162520133))) (.fork (leaf 55530236715013) (.fork (leaf 81000834017453136398098442) (leaf 4243725))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 37934023614467)) (.fork (leaf 42336097181701) (.fork (leaf 37935634227203) (leaf 4227437)))) (.fork (.fork (leaf 4227373) (.fork (leaf 127004935774343) (leaf 125909316706469))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 113812943986823) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 4227341)) (.fork (leaf 1089541) (.fork (leaf 111225898279995991999184976) (leaf 46734412161093)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 4292961) (leaf 4362477601))) (.fork (leaf 1777753) (.fork (leaf 91819355463811) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 4473315) (leaf 95118293082253))) (.fork (leaf 125905692598437) (.fork (leaf 114912858284177) (leaf 4260209)))) (.fork (.fork (leaf 4424145) (.fork (leaf 129968307051481475121987726) (leaf 95119232770189))) (.fork (leaf 1957999) (.fork (leaf 4292939) (leaf 4227405))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4456879)) (.fork (leaf 4440547) (.fork (leaf 4243765) (leaf 118207768879239)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 131407277777123) (leaf 4440475))) (.fork (leaf 1105927) (.fork (leaf 66528306044981) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 4260217) (leaf 4227381))) (.fork (leaf 1220629) (.fork (leaf 128108474425541) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 113643749955258445145505848) (leaf 66528440279095))) (.fork (leaf 53332287332425) (.fork (leaf 147498100659037338362216648) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4227449)) (.fork (leaf 4227365) (.fork (leaf 4260151) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 1417261) (leaf 90673421238059478307651620))) (.fork (leaf 125905424130181) (.fork (leaf 7147429601283) (leaf 469803011))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 93696104730989123407855654) (leaf 12644987756547))) (.fork (leaf 43435608825863) (.fork (leaf 110621361574202983892762670) (leaf 1433647)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4260119) (leaf 62129454227529))) (.fork (leaf 62129454243913) (.fork (leaf 1908841) (leaf 4227337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 93091568025198314593337380)) (.fork (leaf 66528305913909) (.fork (leaf 124527476834463938610626700) (leaf 139103053652125)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 1252872095844639916863203786938) (leaf 140200686117039))) (.fork (leaf 12953575613) (.fork (leaf 129968307114532419996565670) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4456873)) (.fork (leaf 250) (.fork (leaf 129968307114532419996532878) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 4440493) (leaf 1941613))) (.fork (leaf 121510062301381) (.fork (leaf 117877573070759544562450567) (leaf 131405666967751)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 100949364581849158054887438)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 1679437) (leaf 1171471)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 4211023) (leaf 4227425))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 140202699579551) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 119307280507029) (.fork (leaf 130307766132963) (leaf 4407711))) (.fork (leaf 4456849) (.fork (leaf 129361999467265690067828876) (leaf 4473221)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4424109) (leaf 4424093))) (.fork (leaf 4424069) (.fork (leaf 42336231399437) (leaf 59928551710789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 56630151028807)) (.fork (leaf 1253401) (.fork (leaf 93091568025198314593337364) (leaf 99516339626117)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 118208171532423) (leaf 4260191))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 106390194929471083827036192) (leaf 139035177109789777520525452))))) (.fork (.fork (.fork (leaf 121506572230805) (.fork (leaf 4538829) (leaf 4456913))) (.fork (leaf 4555181) (.fork (leaf 138430640403999518663131274) (leaf 4407755)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 37934560485379) (leaf 84628054252200188107194376))) (.fork (leaf 40133852209157) (.fork (leaf 30238247673863) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4227393)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 4325697) (leaf 4334095)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4260161) (leaf 99135164195684672269221896))) (.fork (leaf 106115691372703) (.fork (leaf 40133852209159) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 10201030680) (leaf 99517145063557))) (.fork (leaf 4276601) (.fork (leaf 66526963769369) (leaf 91818818592899)))) (.fork (.fork (leaf 128107668971721) (.fork (leaf 128104447402149) (leaf 147498100659037338362216616))) (.fork (leaf 29140078370853) (.fork (leaf 118209782161559) (leaf 131781917195880447467618452)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 127550160291364786691915910)) (.fork (leaf 4456871) (.fork (leaf 4424117) (leaf 4440451)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 4276521) (leaf 89464347826477860678582308))) (.fork (leaf 134705812644067) (.fork (leaf 22541666164741) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 53332690051105)) (.fork (leaf 53332690018337) (.fork (leaf 100949364644900102929432590) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 4243733) (.fork (leaf 55528357437477) (leaf 66526963769429))) (.fork (leaf 125907571875973) (.fork (leaf 39033266823171) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 136617030286625992707948676)) (.fork (leaf 4424137) (.fork (leaf 4424133) (leaf 127008828350631)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 118208171548823) (leaf 100615985504407))) (.fork (leaf 66528037642281) (.fork (leaf 106114751783057) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 29139809902597) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 79791760533807327459983364) (leaf 125905692565637)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 9060786307) (leaf 106114751733905))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 128107132035271) (leaf 120900256527653245146988680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 106114751766673)) (.fork (leaf 103914386186389) (.fork (leaf 114908697059469) (leaf 3959660571)))) (.fork (.fork (leaf 1990715) (.fork (leaf 942139) (leaf 1925179))) (.fork (leaf 1597499) (.fork (leaf 1335355) (leaf 483363))))) (.fork (.fork (.fork (leaf 1204283) (leaf 483347)) (.fork (leaf 1138747) (.fork (leaf 483339) (leaf 67623924883483)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67624193450011) (leaf 67624059232283))) (.fork (leaf 6107389979) (.fork (leaf 129363770408741611182047372) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 4325729)) (.fork (leaf 106115557138589) (.fork (leaf 100344827939109294114947084) (leaf 4260193)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 90068884532267569981440010) (leaf 4210987))) (.fork (leaf 53332689936415) (.fork (leaf 1109271653573455062324326301856) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 935920755438411884356153589818) (leaf 69826572574823))) (.fork (leaf 68727060930605) (.fork (leaf 4358523) (leaf 4342043)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293663) (leaf 4292987))) (.fork (leaf 69826572574767) (.fork (leaf 62129856897071) (leaf 114852675792886373586534460)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 15771959336)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 4440525) (leaf 4424141)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677910161) (leaf 4456911))) (.fork (leaf 4407759) (.fork (leaf 139639713752531290929283214) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 110510650499205)) (.fork (leaf 110510650499207) (.fork (leaf 110512261177481) (leaf 68725987057693)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 15772221512) (leaf 15772254284))) (.fork (leaf 15772270670) (.fork (leaf 126945623585573977877397636) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 139035177109791426989342860)) (.fork (leaf 4211067) (.fork (leaf 56627600613383) (leaf 24741763391493)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738221912093) (leaf 1302559))) (.fork (leaf 79724190736521) (.fork (leaf 97316510998665) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 15771828248) (leaf 69825498701855))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 53332555767837) (leaf 110511187370119)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 1122313) (leaf 15944059559941))) (.fork (leaf 100616656707719) (.fork (leaf 52228882915351) (leaf 84628054252200188107210760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 139639713815582235803861190)) (.fork (leaf 118211393167559) (.fork (leaf 1826911) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 4473303) (leaf 4440531))) (.fork (leaf 4489679) (.fork (leaf 128106595147973) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 69827243729007) (leaf 68727732084845))) (.fork (leaf 109412615250051) (.fork (leaf 4407767) (leaf 4407763)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 46731190542357) (leaf 128107668906181))) (.fork (leaf 106115288604825) (.fork (leaf 69827243663455) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 12953526433)) (.fork (leaf 12953526449) (.fork (leaf 106113677910169) (leaf 13745036271623)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 1286173) (leaf 4440541))) (.fork (leaf 4276489) (.fork (leaf 79791760605869320014209030) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 22541129293829) (leaf 22541129293831))) (.fork (leaf 68727060930661) (.fork (leaf 69825498701903) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 4243741) (.fork (leaf 69827243663423) (leaf 59927477723173))) (.fork (leaf 4227353) (.fork (leaf 4309265) (leaf 4227345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 51129237069845)) (.fork (leaf 69826572574799) (.fork (leaf 61029271330831) (leaf 43432789811215)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 66528306077785) (leaf 62129856946281))) (.fork (leaf 68727329300565) (.fork (leaf 68723839311901) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 100949364644900102929465358)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 51132458688525) (leaf 59929625468941)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 100344827939109294114947140) (leaf 68725987057741))) (.fork (leaf 57731139264581) (.fork (leaf 61029271330891) (leaf 4260175)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 100948774286038799349235726)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 100344827939109294114897932) (leaf 40133315338247)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 39034206347267) (leaf 86441664369572614550765582))) (.fork (leaf 69823350956063) (.fork (leaf 57731273482311) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 4325757) (leaf 4309325))) (.fork (leaf 33537051025421) (.fork (leaf 57730333745221) (leaf 68727732019293)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 59929625469003) (leaf 52228882915343))) (.fork (leaf 100065759117336) (.fork (leaf 106115288719529) (leaf 109961363914776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13423370312)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 64328477483107) (leaf 2089087)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 13690830859) (leaf 41233498071043))) (.fork (leaf 13691740236) (.fork (leaf 120900256599710839184916616) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 113263120072776) (leaf 13690830915))) (.fork (leaf 13825065027) (.fork (leaf 1794115) (leaf 1531971)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 14698479688) (leaf 112163608428616))) (.fork (leaf 113263388508236) (.fork (leaf 13825957966) (leaf 14698528846)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 91277957943850287122169870)) (.fork (leaf 69823350956079) (.fork (leaf 4407735) (leaf 42333143965709)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 39033669476355) (leaf 127008023060679))) (.fork (leaf 59930430972003) (.fork (leaf 129363770408741611182047396) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 4260167) (leaf 4260127))) (.fork (leaf 42332338626565) (.fork (leaf 4362592317) (leaf 4243837)))) (.fork (.fork (leaf 4210975) (.fork (leaf 13423108168) (leaf 154147487882384119948886206))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 4456887) (leaf 12550848566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 40134925950981)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 55528088969221) (leaf 55530505150469)))) (.fork (.fork (leaf 4440501) (.fork (leaf 106114751783081) (leaf 131781917195880447467733140))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 146893563953245979992965286) (leaf 4407783))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 68723839311925)) (.fork (leaf 68727329169461) (.fork (leaf 54430859288579) (leaf 942099)))) (.fork (.fork (leaf 50033081294923) (.fork (leaf 4555177) (leaf 4538825))) (.fork (leaf 11274616851) (.fork (leaf 110512261243017) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 548875)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 99517413499013) (leaf 67627952005219)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 11274616843) (leaf 102762974726248130400632852))) (.fork (leaf 68727597867093) (.fork (leaf 2348851203) (leaf 942115))))) (.fork (.fork (.fork (leaf 745507) (.fork (leaf 286739) (leaf 286731))) (.fork (leaf 4496580611) (.fork (leaf 96114251522628260181950494) (leaf 25841275035655)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 95509714816837451367415836) (leaf 113643749955258445950943288))) (.fork (leaf 110512261111943) (.fork (leaf 110512261111941) (leaf 132386453901671256282251430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 93696104730989123407855638) (leaf 30238650343447)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 942091) (leaf 54429248413699))) (.fork (leaf 54428443107331) (.fork (leaf 6913040483) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 8523849851) (.fork (leaf 113039213249465437307715638) (leaf 4211063))) (.fork (leaf 6913024035) (.fork (leaf 67626072629275) (leaf 29139004497941)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 79791760605864921497911300))) (.fork (leaf 6107144219) (.fork (leaf 1946378251) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 14844816416771)) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 4227453)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 55531981545509) (leaf 65427854876711))) (.fork (leaf 20341837570051) (.fork (leaf 55531042086981) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 40134925950983) (leaf 66528306045013))) (.fork (leaf 55528894308389) (.fork (leaf 11545476112387) (leaf 106115288719513)))) (.fork (.fork (leaf 4243813) (.fork (leaf 8523833403) (leaf 8389615675))) (.fork (leaf 1794107) (.fork (leaf 1531963) (leaf 1990747))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1990667)) (.fork (leaf 1925211) (.fork (leaf 1925139) (leaf 12214755382)))) (.fork (.fork (leaf 4243739) (.fork (leaf 10201489432) (leaf 1794163))) (.fork (leaf 1597555) (.fork (leaf 1532019) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1138803)) (.fork (leaf 67627683438643) (.fork (leaf 1925131) (leaf 4496351235)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 942147) (leaf 64327403610181))) (.fork (leaf 54428711542787) (.fork (leaf 54428308889603) (leaf 4496384003)))))) (.fork (.fork (.fork (.fork (leaf 2348900355) (leaf 4362575905)) (.fork (leaf 4362592289) (.fork (leaf 53330676293649) (leaf 1318945)))) (.fork (.fork (leaf 4260121) (.fork (leaf 21442020302851) (leaf 4243821))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 20342374440963) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 132386453874649108426571926) (leaf 61027123585067))) (.fork (leaf 68727732019261) (.fork (leaf 93696104730989123407757334) (leaf 30238650327047)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 4260159) (leaf 4211055))) (.fork (leaf 21441483431939) (.fork (leaf 39035280089091) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4210983)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 51129237069837) (leaf 34636696870927)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 4260137) (leaf 61027123585063))) (.fork (leaf 4325753) (.fork (leaf 4309289) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 146289027247455171178430628)) (.fork (leaf 147498100659037338361987240) (.fork (leaf 151125025727869210456654004) (leaf 69827243728991)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 51131384569883) (leaf 69827243532351))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 35738221977629) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 68727731888189)) (.fork (leaf 56631493189671) (.fork (leaf 16980599019) (leaf 15772459235)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 138004481728715) (leaf 138004750229731))) (.fork (leaf 138004616012003) (.fork (leaf 114912858317001) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 113811198828687) (leaf 122609976598687))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 40133315338245) (leaf 127005875314855)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 84628054144109948558278664) (leaf 12645390409731))) (.fork (leaf 15944730714125) (.fork (leaf 97926681079912863791333380) (leaf 113643749955258445950943320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4522395)) (.fork (leaf 4496449539) (.fork (leaf 2348965891) (leaf 24740957921293)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 4538779) (leaf 4555259))) (.fork (leaf 4489723) (.fork (leaf 10939990040) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4358521) (leaf 46732801155093)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 13422362643) (leaf 13422362659)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422714952) (leaf 10201096216))) (.fork (leaf 10200834072) (.fork (leaf 11274616867) (leaf 10201292824)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 82209907429036952849055752)) (.fork (leaf 109963377180726) (.fork (leaf 53332555800657) (leaf 62128917192721)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 4292881) (leaf 33537051025429))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 92487031319406406267060242) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 4358465) (leaf 4342113))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 91277957943850287122169894) (leaf 4210991)))) (.fork (.fork (leaf 4210959) (.fork (leaf 1499191) (leaf 106115288703145))) (.fork (leaf 65425170161687) (.fork (leaf 12080021539) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 62129856700463)) (.fork (leaf 68727597867061) (.fork (leaf 2007157) (leaf 4211007)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 22541666230281) (leaf 6778806307))) (.fork (leaf 2348867587) (.fork (leaf 1990691) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335331) (leaf 67627683438675))) (.fork (leaf 118209782210711) (.fork (leaf 4211015) (leaf 1925267)))) (.fork (.fork (leaf 1925259) (.fork (leaf 15772442787) (leaf 15772442819))) (.fork (leaf 37933755179011) (.fork (leaf 4210995) (leaf 139639123456720932223631502)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 4260105)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 59927477723179) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 98531217821735768159698950) (leaf 13691150412))) (.fork (leaf 59929625468997) (.fork (leaf 1613893) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 4309321) (.fork (leaf 12080537652) (leaf 11543666732))) (.fork (leaf 12953460897) (.fork (leaf 4243773) (leaf 8523833459)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 7718363235) (leaf 1925235))) (.fork (leaf 1990771) (.fork (leaf 7718330403) (leaf 7718330435))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 153543024963568506460930236)) (.fork (leaf 139104127590605) (.fork (leaf 89464347790445215167578120) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 142057860575698924233867414) (leaf 16846250171))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 142057860602721072089448598) (leaf 4407775))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 139105067180253)) (.fork (leaf 10201686040) (.fork (leaf 69827109511271) (leaf 13691805772)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 124807926014083) (leaf 124807791796355))) (.fork (leaf 118209782145159) (.fork (leaf 4456919) (leaf 16309141582)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 112710479093893)) (.fork (leaf 2023543) (.fork (leaf 100615985488007) (leaf 141304224768237)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 4489665) (leaf 4440557))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 135805324288227) (leaf 4473267))))) (.fork (.fork (.fork (leaf 62126769446929) (.fork (leaf 132384387839312852956790934) (leaf 4588009))) (.fork (leaf 4596271) (.fork (leaf 4571561) (leaf 4505987)))) (.fork (.fork (leaf 1384489) (.fork (leaf 147498100659037338227769512) (leaf 4506089))) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 135805189939383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 141304358985975)) (.fork (leaf 4489729) (.fork (leaf 14844413698051) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 64327672045637) (leaf 4325657))) (.fork (leaf 12214255651) (.fork (leaf 2072701) (leaf 4456863))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 61029271330887) (leaf 81604190059559036492267526))) (.fork (leaf 62126769446959) (.fork (leaf 51132995510293) (leaf 98530627489893313900199942)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 4309323) (leaf 4260111))) (.fork (leaf 4325659) (.fork (leaf 13825064995) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1597475)) (.fork (leaf 1138723) (.fork (leaf 64327672045589) (leaf 12214362166)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 1990723) (leaf 1925187))) (.fork (leaf 1204291) (.fork (leaf 1138755) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 4211071) (leaf 13690830883))) (.fork (leaf 4362592305) (.fork (leaf 1450033) (leaf 1335363)))) (.fork (.fork (leaf 4489643) (.fork (leaf 13745439023113) (leaf 43435743043599))) (.fork (leaf 62129856913457) (.fork (leaf 4440573) (leaf 4456905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (leaf 4440571)) (.fork (leaf 4424189) (.fork (leaf 88859811120682653817520134) (leaf 4276531)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4260143) (leaf 4456935))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 42334217707533) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 59927477723149) (leaf 25840603766799)) (.fork (leaf 140203773452495) (.fork (leaf 16309379299) (leaf 68727597867109)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 136617030286623793684693124) (leaf 139104127393965))) (.fork (leaf 4227413) (.fork (leaf 12214255635) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 11543085075)) (.fork (leaf 2080595987) (.fork (leaf 1275125763) (leaf 45631544647683)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 46732801187861) (leaf 81605370723237347941498886))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 151729562424653919393988790) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 138005287166179) (leaf 4424193))) (.fork (leaf 4424129) (.fork (leaf 139034586759936223286427788) (leaf 10671595675)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 4243749) (leaf 69823350956087))) (.fork (leaf 11543273516) (.fork (leaf 139104664461493) (leaf 4440549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559265)) (.fork (leaf 9346855575561) (.fork (leaf 88859811084653856798556166) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 1548349) (leaf 15772475619))) (.fork (leaf 56628003282983) (.fork (leaf 131407143362735) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 2080595979) (leaf 1138707))) (.fork (leaf 13826023502) (.fork (leaf 140203773255855) (leaf 13087703092)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 15504007363) (leaf 15369789635))) (.fork (leaf 1990851) (.fork (leaf 1925315) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 124808194449539)) (.fork (leaf 4362575921) (.fork (leaf 4309257) (leaf 12080021515)))) (.fork (.fork (leaf 4211039) (.fork (leaf 11543085067) (leaf 13825064971))) (.fork (leaf 738254851) (.fork (leaf 738238467) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1335307) (leaf 1204235))) (.fork (leaf 1138699) (.fork (leaf 1794067) (leaf 1531923)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204243) (leaf 22542605918217))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128108608643271) (leaf 142057860602721072089546950)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985951) (leaf 142662397308512430324252824)) (.fork (leaf 4522451) (.fork (leaf 4424153) (leaf 4325715)))) (.fork (.fork (leaf 4309347) (.fork (leaf 1482805) (leaf 46734412128261))) (.fork (leaf 3959644179) (.fork (leaf 4440565) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 1275109379)) (.fork (leaf 12214255627) (.fork (leaf 13825171534) (leaf 12080341044)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 6107160603) (leaf 1597531))) (.fork (leaf 1531995) (.fork (leaf 1335387) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1138779)) (.fork (leaf 745483) (.fork (leaf 67626072694811) (leaf 1794139)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 12953559225) (leaf 12953575609))) (.fork (leaf 11543863340) (.fork (leaf 94018647187587) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 1794243) (leaf 1597579))) (.fork (leaf 13825761358) (.fork (leaf 13691543628) (leaf 11544059948)))) (.fork (.fork (leaf 1794211) (.fork (leaf 124806046703747) (leaf 124805778268291))) (.fork (leaf 124805644050563) (.fork (leaf 1335443) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 1597587)) (.fork (leaf 94568200896536) (.fork (leaf 112160387203096) (leaf 64328208916533)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 127007486189767) (leaf 112161729380396))) (.fork (leaf 113261241024556) (.fork (leaf 142057860602720521998090390) (leaf 131406606491791))))) (.fork (.fork (.fork (leaf 4538839) (.fork (leaf 4506087) (leaf 4505991))) (.fork (leaf 4555191) (.fork (leaf 4522423) (leaf 4325683)))) (.fork (.fork (leaf 4260223) (.fork (leaf 62129856913489) (leaf 112162266251316))) (.fork (leaf 112162400469046) (.fork (leaf 35738356146207) (leaf 81605370651179753903570950)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 122606218076311)) (.fork (leaf 62129722695761) (.fork (leaf 4440517) (leaf 4440469)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 62129856946257) (leaf 16309092424))) (.fork (leaf 65424633258007) (.fork (leaf 4292907) (leaf 4292959))))) (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4292975) (leaf 4292911))) (.fork (leaf 100067638165556) (.fork (leaf 4227397) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 132386453901671256282251414) (leaf 16308944950))) (.fork (leaf 16309125196) (.fork (leaf 138005018599603) (leaf 16308928564)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 4276563)) (.fork (leaf 4227357) (.fork (leaf 34636696870935) (leaf 69827243728959)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 98966247473176) (leaf 54431396159491))) (.fork (leaf 6913024067) (.fork (leaf 6778806339) (leaf 53332555735073))))) (.fork (.fork (.fork (leaf 4227349) (leaf 13690953804)) (.fork (leaf 131404458746027) (.fork (leaf 119311039013063) (leaf 119311039013061)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 113261912113206) (leaf 138005152948451))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 134706081079523) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 16308863020)) (.fork (leaf 112711552835717) (.fork (leaf 62129454063665) (leaf 13825630286)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 13691412556) (.fork (leaf 11543928876) (leaf 1990803))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 85222285795459) (leaf 85222151577731))) (.fork (leaf 13087432835) (.fork (leaf 123318403314792081432674440) (leaf 116008879808643)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 112713566560397))) (.fork (leaf 4424085) (.fork (leaf 139101174472861) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 16309330147)) (.fork (leaf 4489675) (.fork (leaf 140204578889951) (leaf 135805190037671)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 33538661834789) (leaf 113813078204559))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 112161460944936) (.fork (leaf 11275493416) (leaf 16308830248))) (.fork (leaf 12953559217) (.fork (leaf 140204578889967) (leaf 119309428007063)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 132990990575935767857922200) (leaf 132386453901670706190794902))) (.fork (leaf 106115288719541) (.fork (leaf 122109330011298504530632850) (leaf 122610110881943)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 135802102669463)) (.fork (leaf 130305886871749) (.fork (leaf 134702591025301) (leaf 4473273)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4407703) (leaf 17248559289))) (.fork (leaf 55531042021381) (.fork (leaf 127005875298439) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 140200686117047) (leaf 125906229502117))) (.fork (leaf 62129722499121) (.fork (leaf 4292895) (leaf 64328209031205)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 4211047) (leaf 4440485))) (.fork (leaf 23641312026627) (.fork (leaf 1275158531) (leaf 17248559281))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 122609439694991)) (.fork (leaf 65424633159703) (.fork (leaf 12214558774) (leaf 942171)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 14698086424) (leaf 4227389))) (.fork (leaf 14698217512) (.fork (leaf 14698315828) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 1990875) (leaf 1925339)) (.fork (leaf 1794195) (.fork (leaf 138003407790235) (leaf 138003407855771)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 4292927) (leaf 11275624488))) (.fork (leaf 1532067) (.fork (leaf 1597627) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 1990795)) (.fork (leaf 12550766636) (.fork (leaf 12550602776) (leaf 12550733864)))) (.fork (.fork (leaf 1990843) (.fork (leaf 1925307) (leaf 1532051))) (.fork (leaf 1532043) (.fork (leaf 13825564750) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 16846250203) (.fork (leaf 12550832180) (leaf 4424181))) (.fork (leaf 17114816699) (.fork (leaf 16980598971) (leaf 12550643867)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001394393243) (leaf 14698373275))) (.fork (leaf 12550627475) (.fork (leaf 13087367299) (leaf 12080930868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 15504007331)) (.fork (leaf 15369789603) (.fork (leaf 130307497681061) (leaf 131407143526567)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 12214951990) (leaf 12080734260))) (.fork (leaf 10537361547) (.fork (leaf 14698111115) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 12550660251) (.fork (leaf 11677425710) (leaf 128759233702949702855835786))) (.fork (leaf 139104127590573) (.fork (leaf 140200686117023) (leaf 122609573945543)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 56628003266567) (leaf 57731273482279))) (.fork (leaf 61029942616163) (.fork (leaf 90719172731011) (leaf 127550160255335989672951942)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085293949090) (leaf 4292879)) (.fork (leaf 4276535) (.fork (leaf 57727112241189) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 4407695) (.fork (leaf 15772074038) (leaf 15772008494))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 97316511015053) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 4489677) (leaf 4522399))) (.fork (leaf 4506063) (.fork (leaf 37850546188) (leaf 41478251061)))) (.fork (.fork (leaf 4964915) (.fork (leaf 37716295688) (leaf 57727112241161))) (.fork (leaf 5145195) (.fork (leaf 5227125) (leaf 5309055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44297167421) (leaf 5489301)) (.fork (leaf 5571231) (.fork (leaf 5653161) (leaf 5735091)))) (.fork (.fork (leaf 5817021) (.fork (leaf 48458424905) (leaf 5997267))) (.fork (leaf 6079197) (.fork (leaf 38387613732) (leaf 6161127))))) (.fork (.fork (.fork (leaf 6243057) (leaf 39193231434)) (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 53290852951)))) (.fork (.fork (leaf 6513241) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 43433863667727) (.fork (leaf 34637770743847) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 11677884462)) (.fork (leaf 113810124955783) (.fork (leaf 83022322917507) (leaf 61027123585039)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 4407791) (leaf 11677319203))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 11677491246) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 4456943) (leaf 53332690018385))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 4489709) (leaf 4489629)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 11677319179) (leaf 11677687854))) (.fork (leaf 95667712540696) (.fork (leaf 126945623585576176900653188) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 109962840309806)) (.fork (leaf 16308879406) (.fork (leaf 4473223) (leaf 11678146606)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 142057860602721072089546902) (leaf 4522397))) (.fork (leaf 4506061) (.fork (leaf 4506083) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 135804250415255) (.fork (leaf 95668786282536) (leaf 8255135803))) (.fork (leaf 14698266670) (.fork (leaf 17114816731) (leaf 11678277678)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11678081070) (leaf 61026049777679))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 128106595147913) (leaf 128106595131529)))))) (.fork (.fork (.fork (.fork (leaf 38790381618) (leaf 46176444995)) (.fork (leaf 5538459) (.fork (leaf 5456447) (leaf 38521847846)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 46981849669) (leaf 47787254343))) (.fork (leaf 5915337) (.fork (leaf 49935000141) (leaf 6177513))))) (.fork (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6349397))) (.fork (leaf 39058980934) (.fork (leaf 38924746820) (leaf 39998783592)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 119310502109321) (leaf 128107668906121))) (.fork (leaf 39461732434) (.fork (leaf 4456855) (leaf 98)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.holeEC 0 (by decide)), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩, ⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scIncC 5 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩, ⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scIncC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 19 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 8 (by decide)), (sz.scIncC 8 1 (by decide))⟩, ⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scStep1C 6 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.scIncC 9 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1578e4082a04088101538740813040242076103c8818843dc20f01022882e440082085080a7c280416c20051049080f043c021d21018887e440a420f910190804840802079100a78029e1ac2041103d082e840a2200a680a7c204400221fe102308220439420fa1030081f8437220fe105c880e44028f0a810d20403de0e0200f70cc08710437021d0104608364437420ba106b08035c3b220e610d3081184028e00378350800dc02970a810d504051e11021ca107d0804fc0c0100f78025823041b220ba106b08035c0a4203c10470803da02870701074087e840c02008f009f8660417c203e10ef08046c09021c6102c8875841e01013f8d808118438821c610e808046c33221c8104c882a04050204410f40804ee1a82013780a082602021f05610310404ce05420d81030082e843f420042807bc390417c20a8101f0811040d421de106a08046c032200970e30402ee0e0206810d408006c1502028107208720403820c81008d835040a821c610f4883a44330100db802b8017c330100d383488032c01a61fa10d488180401b605e10e6083d0401e60d6105d0820840d021a8103f08006c150202810f8887204190200bb008d8718201b70261006d8208201cf062101708324201b70a0103808036c01ce03c10e008138411c2040102488258402c21e610db0839843c0206610f08869841522029101d082e841c2207e1007b804cc0d021a81054080a041c820c81008786602026707010e808710433020e41007082a04012e012f83508220201cf1dc10e888148402c200e70e488278402220c90806dc280416c2092101e0874843b820321006d404ae15021c81008d4049e18c20d608069c280401a600c38248810043802032101e087484112203110ee081484124200c30090802ac018d00c38e6083d0401e6009104108006c39421f1107d08180201a7070107408034c0d021a81054080a041c821c81064082b04330200c30091c37840bc20f4106b0820841e22001b008d81c4438c21b11008fc2c441e0100c380618031a02370e810f8083b841e0100c385008044c0186011780908148406c203c10f008700436c200db806d8100202270a0105b08248407821d210188877043a220521019080584098204010688814440c22091107d08044201870a010740802ac3b821e610db080f041cc21e010e00819843c221a6101b081004018604c104b0802bc0c421ee1078080084021f04610440402be1d0219610f1086f840ec20f01070880204015e08808055c280402c219e10055807840802061103104034e01e600d28085c1e84005500ab8e0080c8407821d210ee081484124219e100908130403c21a1103104034e140200d3023080984104200ab0083c258408021c01019080f043a421dc1029082484020700e70090403fe0a4201208055c2804142201610ee08798436c203c10730878043802021105b08198434c21c1101b081004024204c10e20803ee3a021b810dd0803dc11020c8101408304401f60d610208802aa01f70811000887f840ac20fe1031081f8437c20600807bc7284015d00d38380866041c820be1054080f840d421de10069403ce1bc205e10e608358400560ba08069c280401a600ef820087004064203c10e90877040a42092100908031c01cf01610cf08278403c206208069c28041d0200d30073803ae11021ca1001083c043dc20ee104108258402c21dc10f3086d8407820e610f0081b8416c206610d3086b8406c20ae10310802bc098202e10e708338201cf0e8104d0802041e0219610f808208412c201610ee086d8407821e0102708238416c2036100708188402421f6107b08038e03420ea08069c120438c21ca100678740401a600df81308208401b7096100b04035e024204c102b081d840c4100d387408770436c203c10f0082d8406c201210630875841ac20f0102b0865840c4100cf8dd0809841042096100b0879841cc206610d30802ba01970a610063c0984104100c3838081a0435020a8101408390419021981005fc118438c100bb83808318408c21d010cc0802de0d0200b3854083902015f0861003082284194206010fd083e820157070103508320415020281072086a04330203810dc0874040f421ba105d08029e07421da08051c36840b420620804fc6c04054207810e8082a84013719a104c04025e134201a10049c7a841d41008f838086c040d420c8105a082a0405020341072086a8435021d41001b8022e1a8205410cc082a840542008784c08020e05821d00803fc72841942007b82508228200cf02010110802843e420f208009c28040e421b21000982c8400ce04010e0080404064203c10f00874841a42052107008248400de007307a081d0400ef01210260801dc3c420e20803bc188434420a208039c080404421c2106108000200df02010210820840001006b8740800843f810067850083f040f821bc105e08000c007603c10ee04015e0e02005702a0807043a82028101a086a043d820b8106e087d0200af070102e086704170200570fa04018e36020b810dc08160413820980802fc1c0400be0d4100e087504050203410d4087b0437020ec10d604017e0e02094103608016e37021ac1002bc6a0400a7028105604013e0e020681022086e0412820d408025c390403020a81014081a0408821e810023c35040a821b0105c086e043c8202c104c04010e39820cc10260400fe118200c10fa0400ee1e8207410da0400de0e021b01064082d04050203410d40875041a82054104a0805043a021e4104c0400ce0e020e4103208690433020a410120871041881002f87408110410820a810020872043f020f0107c081e02005707010d8086e04170203810ec08009e1b0205810011c660413020181000fc0a043d01001b874081a0435020a81014087204190204810440802043e020f00800bc1c0436020b0101808740200270a010100834040a0209010007c1004000201010005c78041c010007810081804340200008001c280404021c010600810041002) (ReplayFast.packedGroup 6 0xcc100698398417a20cd10f3080f443b220951004b4092e049602670eb08118404850267813381f8405421991013b81a0415020701013dc390408c21980813bc1c043602081100088774408c21d6100d0866041d420e4100c082a04050206a101c887d443d02048107a88260432c219a10129806fc370203c1006883f840a4208d1073087f8402420b5101e887d841ba102678135809cc3a021d6101688668404cd02738d8083a040a62068102d886a0415020041014086a8433621c81009887e0416620c810240802041e020d5104d881e043a621cd100d882a840c621eb104c0828c405a202568137c26c41e01026b838083a04102204610eb0866041c820a81034081a8417621f510e80812041ea202d104d887342049707010d8083a0410221a9102308758403420ea101218092c334202d10133866041c820181054080a040d420bb10fa887a0409020f5104c0826c43322022a8133c0a8404be0267024081a8412620c8105408010405021aa10fc0878c41822022e8133c3a0404ce0a8103d886ec4176203910e68808bc13621e81078080a04132102678d8083a0435421c8104c083c0406620d5106d88027c076202638140876c204bf1b010340816c4150200410d5082cc404b709810198836c2049707010d8083a040a62024b0cc080a843a02068102d886a0415020041014086a8433621c81009887e0416620c810780812041aa209b103c0874c403620aa1031887ac413020a31012bc3ac40d61024b84088390415020681035087d443a02048107a881f8432c20ba1012980f0404950253847082d8413a2024f8da88188204971ab10123c0e8405210243838083a043e220591010bc6604024f0f01011bc2f8407c21de0810fc2984043e1fa1011b81802043f021f01e08700404220ab105b0808dc0c020127044081a8419020a81014083904354206410d2086a0418220a41010b874041722016f0dd081e440b020121011fc2e843b220cc107308698405610217850081c04360208110008872c438820c610cd0866041ac209810248808c408020b8102e883f8419620217025881e44116101278e508064c37c20cc1031082e843dc200d3073087644024205610093808fa01a70a010f088698401a5023f874081e440ac2021706b0871840f4200210dc083c0404770681054087202046f02230119c1c04360208110008822040d420931064082a04008202810720802c435421a410fc0878c435020c1101178660438821d010dc08089c332207e104c083f8402821f310798408be0e021b010408800440542009f0e8082e0433820c610cd083f84130207310198830c2043f07010d8082244062205210090813040f221b31010f8088c110206a10498832041502004101408390435421a41059886a04044e1c410cd086604130201330115c0cc43a6102278d80874041a62199101288260204471ca101074087e14020601002182e84042e08810e508034e1f4200d3010dc7b4401210217838086c040a6206a1049882a0400820e410d5081904348201310f18829041c620b910128818c434621c4104c0828c43302023105508084e38620c308107c328403f608a08105c0e84022102078728807da0407062100ffc0f0416c101fb8218807de3ca2083100f9c25441cc20c5080f7c7b840c4100d385008034c03d70ed100f3c28040802003100f1c700407821fd080efc72843e22060100edc3e8435a20cc100484053e029e0fd103e886f440c420b6101e0822440622195100dbc06dc03af1c6100e9c00dc037501b78230805ee14020e8100dd8021c09021ca10eb083c040b2201d10300822843f420fa10d688330409421ce100484053e1d02014f00bd818043f4201b700dd812041102008104d08021c1e02196100a8806fc039f0b6100e5c034407820e610ee08148411a20bd1066880f44012f0121050087744012e0b510fb08374401c205d10ce886782037f01bf0310823840782052104688071e024201c38fb082d42010f07010d808720413221de1054080a0407c20681022087a0417c2008680dfc65840c4201a1075086d4413a101bb838086c040d420c8105a082a0405020341072086a8435021d410043c66041a82054102e08021a036f070107408728403261be1066082e84032e01ab04d0875841e0206d100e88660411420e41002582a040f42044106b0835040a82019102a8806cc0c420561009081484034203c10750823843d4101b385b0806be078219510250406ae14020e8100d183c043dc2062105b080f041122031107d0802443da20ed103a88044a034f06a10e304068e0e020e8103688008433021c6100cfc390403370a8103504065e0e021c810ef082a0407c2044105f0815043d22198080c9c6b440982018f8d30839843b21017b85688023c02f5018b82608061e05c21e5080c1c238400f703c10468405fe05421d01016887342010f0aa10043405ee1022017b0240822043ac201a10750805fc1a82054100c881544012e08e1066880f041cc204d10ca88234401a2007b054087d441ea21961031081d4436a20b50803dc1c041d020e410e40866041e02049101a8865843aa2007a80bfc1c041d0204410420807041502004101408390435421c810fc086a0433020f0106a88027a02f70701074087c440b220ca10cc0822841c820be1054080f8408821de102a083c040aa21ee1003f8654418a203c1073082d8412a201510f28805de1ca2062080a7c6c041d020651001b8059c029e1fa1030081184388208810e30874040b2219910dc8805bc1502044106a08050413021a510f40801040502085104c882e4402e70a510780405be36021aa10d20805ae1302025106204053e3882014e80b3c6a04050201c100b1c71441a81015381e082382029f0e810dc0874043742014f02308220438c21ca100108054c02bf060107d0869841cc21d9102608048400861be105d0818840f42056106b04054e140207e10dc883284174208a100a98056e0a421d9101e08398438020c5102008018400fd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a81a7c280411820d9105d08358405e619d101a387a8401120ea081a5c0f040a41034784708334407820e6102908034401ad032b850083a04065608c106c882e841ac202f30f8483c2405be060101308021c1e020701019b866040e12033b02a080d0e0aa2033f81a88228404971b09012540cee0882084105408010435421f81004f40cde1c821c0905408010408820409040480cce1fe2026106a040b7e008602df03f882c240a421d91017880f041cc21cf1055881b8416c203090d70833c40c421d090278815841a1208b10284824241f62032f85708042206571b010dc082e0405561ba100c080a043d0219a104c08160433220ba10193c0b7c0c01032386908282407821e0105b080d84024204c1018980c7e0c4207610df082e840c02031b846080c5e0fc20b808189c15841ac2030f86c880c2e18c21b808173c3a04010202fb017380c1e00420f008181c280403e204f10478803c407821e010e0082824144202ff8f0483824080102e7874080bec1e0209b1017340bee3bc2008701f080fc417c202aa8173c3a041e020d51030480b9a05df07010328877c4370208c106c882e841ac202f30d0483484141203c10f0082d8406c200d68179c280405e600d705b08248407821d21069080c8405dd02f781048100205e70a01029080d8407821e010e008282405df040101048288205bf0cc101338010a05cf1b0101738390438120181054080104050204410604810243d020809017580fc437020b810cd0826043c8205810cc880024174206010ff880b7a05d70ff106a0405fe0fe201fa8173c1c0405561981046080fc4174202e7054086a8402fe06010660808fc0325017f804f876c402fe028101d8408fe047e07f1045080d440a8207810420801043f0102e7822082ec40a82017f0171c0d440c0202df8450833040fe20192816dc3a0410220f010df88088e39020a810fa840b5e0e020e8100bd8096c17e20081008d8006c39021de1007982a0407c20be1016b87e840c0204610cc080a843a0219a101688088a05af02ab046080fc4174202d703b08130405e21cf106788118409e2008700f8827c205af04610161c0a8c010e09f0812dc096c058502d381e086ac2059f03c10e7882d8405e200d68161c072c394200e304f880aec01e602c304508758408c202cb81218180403260cc105d0823040556004b0163c1a4403f502c387408328403a2060100c98330417421d61015fc23041e020237015540aee0e020e810340802ec1502069107208720403f608a1015bc074433e202b3878082c44330100e380f8837c409e208f10578803c407820e610f00869840be21e51014f8094c01c5029f810380b84053e08a080e5c006c090200f3035082a041c8202ab046082e84039609f100f880a8c09e207610157c33c409821cf1017840aae0e021b8105c0877c4330202a78150808fc0c0102a380f8837c409e208f10078833c407821e010e7882d840be202f100e3c071c0c41025b83808096c3601017b838086c041fa2017b012dc7e840c0204610eb08090c003604810350824c415020041072086a8416621981015087404334202d1012d40a7e35a20ca1030040a6e33e2198080bdc068408c20ea100bd827c403e202978278823c4052703c105b08028a02f705a1012980f04112203110ca88098402f501cf8cc0808c4130101cb81308074a029f082107a08053c13e201f10f788072c039d028f81e080a0e11e204f08145c3bc40ee204008069c1bc4130101cf80e78298401a60a01030080a2c11021ca100c986f84198204f1047882bc401e20cf101e0839843c021cf105b08784434c21b610178818841f42012100f0802441da209110d7840a2e0e020811000881a8419020a810140839040c821a410d40830441482028b0e2083184050619810248808fc17020fe10658813c411e20af101e08398416c21e110d308188401221be1015840a2e172207910143c048405e204f10e78833c2037f09810cd0805ba039f0a0104d0806841d4204f10478803c407821e010e00823843ee21b610f5083dc4080207710db882dc414c2016080e5c3a043f42060105308034c134204610eb08068404860ea100e5812440542027f0340816c435020a81002080a0439021f810598832041e0204810cb0826c41aa21d3103c080dc40aa20253045080f0409a219510ea88128204ff1b0107408204400221d0105c083184334202d1011182a0435421d710e40826041ae20f010198836c4166203b102b880104050203e10498865c43b620971024083f8413620d5103c0805c43ce102238d8083a040d420bb10240873441b6209b1019883c041302001f800f82642039707010d8083a04102200110135866040fc2199107208060417c20a81014080f840d0203910f408778413020f010cd0865843702025307f080f043fc21ab10468839c416a21b51033881884012e1a708069c034c0396022304404072e0e021b010408800440d420c81054080a041c8200b10d508690435020c110cc0871043a021b81011381f8433220fe104c087cc414e20f308069c6c04102200110f8880a84110206a104988320415020041014086a843f020b310d40830443a020b810630866841fc209810198874c404e2078102a8871c41142024b8218831c403e61e5080b5c398412a1023b874083c040476016a810fc2a040d01016b8d8083a041e0202430228826443882004101408740410a21e810cc886e4402d5014f82388053c0d22021f04d082984049606010fd08034c3ac201cb011f809fc039e0e81031080a0c3a020681054087204037e0f008141c72c418c2028306b0409fe1d021961078087204150206a10fa8809fc0901028382b0821c4024205210ec880d8407820e610f008084415621a610db0822c400e204b10fd883ec40561023f8dd083604047e0132813fc204432c20f50813bc14840981026780c780ac2012f0e6100684072e0e020e8102308068433020ea105f080f843bc20f010cb08094c039601be8069c72840326) (ReplayFast.packedGroup 6 0xe4105a087b0433021c6102b486b02094704a30265c6ac4152208c901e08780439e20b610254817c405e204c7811086c24014604c100908130e3ca20b510cb4825a4139104bf850087ca436e21fa900b4879a4080104bb859880104126104a383808114c05220f2104d481a4418d206c9025181ca41cd208690d14819a4008202810e04869a414d2198101348714438d104b7841480eec08ff1ab101e082d840796047e8259c78043ee104af8d588232407821cf105b0812a405e204ab805180fca094f1b89021582e040e521a81021181b2405020f21064086ac4119203c10e7882d84095202f101f983f44017d04a38790831a40d9207290234821a43582038703144127e002202290217816a435420a8100344106e19021c60802fc017c0835049b8e14830a4150200410d50816c4085e0e8905c04125e031205408249c7ea41f520e708247c012433e21c7103c04122e0e0204810e30867c40f5219808243c0004375204008231c2ea408c50483838080ea43b521980823fc2a4411921e010e788282405e20076823dc78840c4104778f94811ce1b5202908237c00441152033f02d4411ae005204678cd48272208c70701010086c841a5205290494826a41052198100f88390438120a810020806a417621c2904288112c3d52045b022983aa40d5200270d548118c07960b61002880f043c0208f1070080004155204f10154804a208c7045f01e083484144209a105c84117e14021c0105b0812a407e603610f00828241c420a210e5482c2408020ca903104116e356208c901e0873c416c204a901788115e079603f28229c22a40152044f8f9480a42089707e10424873441e9203710794410ce1bc205e10e6083d040e521b290594810cc1d12042a8223c000406521b708221c1c0435421a510f4082a04008202810e14868a40302041f021fc66040702043b8788838a2086f1d2904e4410ce0e020d290294824a433021c0900208102410a20e89063082e4402521e290404410be085e1b008215c6c04085603810788838a40c521a290540801040d021a510015810be1452022904c0410ae0e021b010211800ac1452022900138260435421e81054080a043852018102148109e009219808211c1c040d0205b10540801041c820c290cc08107e00920d8102144106e0e02004b002b86602082f1f1102404104e371208288207c00a43f91040b811083f240f92040783108272400a204038f0086f2207ff020105e480f24000103fb8600838043b9203c10f008748407ef052100288372407e7022102608048437c205c901f7c1884339209c881f5c07240fe204f101f3c23c401e203c10f0082d84141203cb0d0440f8e3ca203df81d780d8207b71ec9076440f5e03fe08f081e9c1b24000103cf81e08398435921a61056483e82079702c901af40f1e1cc21c1081e1c6ac4399203c107308084438220411066440efe05a60b6081ddc6c24052102cf8d5880b3c119103b78264830c207670a9105a880ebe3c0205f081d5c0bc4074f1cf1046440e8e0be2039f8f0082a42072f0ae1006440dfe34121f49071040cfe06620f4881adc6e240901039b8fa080e1e1502048881abc0804044207490da482d2406921d4906a481524129201490f2483924378206490d248292404921c4901ab80e1c1fa20143068082c8407270393038083a040736034386a08110410820a8100208390439021f810cc083c04054e002106a880d0c0f01039b838086c041d02019101cd808fc0a82055101ad82a040d020bb1019f866043812018105f080104050203e1042887a043bc20f010cb0826c4004202eb075083a24009608c106c882e841ac203470f5080dfc0b1202c106248080c130206010224874c201071c01019080f043a42052104908035a047f07010d8083a040882084100e082a0400820281072086a8439021f810d40866041e0202a70010835440f02023f05508180413020849004140e6e0e021b0107408378439820ba101cd811041082039705408010405820e410d50872043f0200270cc0826041e0200490550800840f01039b82a080d6c150206810744803ca06b707010d80839043542032a8013c1c04004e1b00811fc1c041d020e410e40866041e02070901a887a441142023f01ad40e5e0e02044100e082a0405020e410d4086604054e1f8881c9c71041d12038f81bb83e2438a2038b86a083cc408820a81005840dde0e020e81002786e0415021a810e4080a041e0201c10560835441a8206c103c44050e0e021b010dc4802ec02361c8104c88021c1502028105c481104009e1e8100a18350411821c410193c050417421d01019382602070f038701bb40c9e37421991019340e1e02c604410540802c4388203838e2880e241e61037f82c48188404060e8905b08180407820227029081e4402410377838083a041d1201d30043871841e020d010cb082c8406ce198102488015c0e120de104608364417420d61034480d1c06e60ea101998070405021a8101bb80dee0c020cc100c987284047d03778ec480cea06e70a0101b787a8404a603c10fe883484144219d106c440dbe140205890cc4818840802092101b5c748406410367850086c041c820181002582a0405020de104608364408821e8105d0835841a82054100c88154406660ea1034480d1c3d4205890cc48188416c20921054480f043a4209810ca880c84031204010450826240941017f80c4805fc1141036380c480d440045035f8f448188206af09a101ab40d6e361201fa81abc3a2405ae0d01059081a2405cd03538d80835040a821a890550826020137044106a040b9e060609f1017380d3e0d021a81054080a041c821aa100e0809840e021b0106a0815041d22032b8cc082a8406470a8904c040bde144202f70d044060e13a2018305a84080e1982004300c981484161202028173c28040e021b010740803cc05de02e7019182884341202090e5080cac05121c8901a786e04170202ab072080604150202810644812243d02071106e0822240b02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f101e0873c4180208c901ff80a420c5f1e99028b40eae36320319014880eac1921062b8630825620c4f0de900ac879641a11061b8d4880ffc0c3601208311c378439820e590dc081f840cb2042e830fc0f040fd1025b85008080434b20a59012c80e8403e205f30148405ee040202210da480d243a921c4900bd8096a0c37034b060040b4e05a60e70830bc39c4052206c902934184e332209808307c71641461060b838081a0435020a81014083904190204168303c3a0404860f0102408180e03361c8082ffc6ac40a420f21078c814620bf70221028c810640ac209c90293818840bef0c590fe4417ce35621cc901e08398416c21c11031081d84199105ef8380811643e221981072087024150200410340821443a0205eb8dc8831020bcf04810e3087584048505e3805182d8407821ab101dd40f1e199203c70e644177e1a52085882edc028c1be205d785b080b4c05210417820b866020ba71981036883c020b9f0d29002c4172e085e1d0082e3c34a40e421f9882e1c1da41f32079882c9c0884356208c901e0873c4095202f102c94149e040202210d8c87a640a4d05bf8000838043c0200510051416be04021e9905cc800043732039882ddc1f4437a2062105b08034400a203c1073087804356205210f8c86f240b7604190d0c816ba0b770221028c80c6413920de9079082e641ce2019901cc416de1e9206310094416ce3b3209c88231c2ca41182046282bdc08841e4206c9078c833243f22199901e0873c4180204a904cc815ec139105af811086f440c420b61002880f043c021f910de4827243632029106cc83c841e320b1882d5c080404420c0102548272436320f21036483c6400020b1902cc866643f921cf104cc415ce03421e290e30815cc1c6105a78500808041bd20e7107908342403321e99074c800040d321a99054c80a620b471c9902004167e04420561020c868640c4209c9038c86c641931059b8500808843fa21fe90fc88046409320f0902cb83c8436320d1904e48226401320e610f8c4165e04020221036483c6400020e010ee4878043a42005106e481884139207190d8c82c620acf020101108159c1bd206c90000830043b9203c10e90814841b920593828c80c64139105678790874641a320519048c8159c0a41058f825486f2407821e010ff4804040a16011882c5c786435a1057b810080004086e0e1902bd80a420b0f0da900004160e0bd2057f830c87f220af71a19050c87f22090f0a010100808643832048682bbc088408320c1904e4874a41e41057380cd869020adf02210090813040ac20419028d4133e360203690f20815020ac7020101488126e10321b70821bc080404420c010254810dc0001046382318126c3742056301fbc13a407ee09a900f881f8408561ea90394812bc0aa503f783b4820a40d1203f70267413fe102204890fa8813fa07ef03ff0600838043b9207e101e0878043a4203f70f544158e08ae09a901308158a0acf03c1055840c8e06460d4082b1c7ba41b02058102b182a0408820d4102b3815ae1512002682b3c3a24009d0563838086c041c821aa10cc0826041382014106a08070405021a81074486e020abf00190f504155e38020101019080f043c021d21029086f24124203f2822bc07c408ae04ef02578155a0ab703c102a54155e085e044303948154e3e52052e82a7c10ac0e51053b8ff483fa407821cf104648152e3e52047702a54115e08ae0543029d813be0fc21ea882a5c152c0521053b8100816040a7604ef04148116c0796047705b08014407821e0103f483804097e000082a5c00a40a8f05170738413be09de082902c0814ea09df0221022f80f041a4208f1029083884144204c1009087884344205c90df48188409e2005105f4813ba016704890059866020a871f2902834115e0fc205810f54814ec105204a70e0080404064203c10f00874840a421bc904908115a0a771b890215814ec0e51053f83808122415820a8101408390435421a810031866020a770701010086c043e52052f0d5887324119203c10730873c418020b61025480fa405e203f307e8814dc00021aa904c08009c35420a81034081a8437021df10e30414de1b520aa90299c2da43bd1052f81008088408ee02910738800a40a5706c906f48149e000209c90ee4874841b9104a7817f82802093704e3024d813ec1d1204a68291c00040a3f000b00284146e0c4205e904e44129e094e050f8287826a20a2f0201011083004095204678233800020a270a010cf4827a408010137809b866020a1f070100f487ba4170205b10211801040ca20b890598830a435d208a90237802a43d5204f3022d82a441dd21e0103744129e14020201000887ca40a0e04f70d5880f041802049f05c0816c408460041032882cc418521ae90200822a408de0e090054816a43d52082905748129c0001049f824f810bc11521aa10540870a209ef0453027b8052e3852014b02174142e140202e90e74810020a0f0201011087004020203c10f0086ac41c021bc9023b80a441ce2046b8235800020a070ce901b48260209f704e90474813ea09ff1bf10fa0413ee099e09a90265813de08a60c290020816c4170104ef8f0086f24139104cf811081da401d208290fb486c240d1204310f28823440be203c10f00812a4152203610148839c4024204b78014813ae1ed209c88271c0ffc18020e010ee480f043c021d2102908234400a20dc902634126e093604a38214822a4009200a902518138a09e704530148813cc135104e38271826a409d60769025b413ae09d604cf027780a4409e70691026b82a0409cd04ef823f8104a09d71b69026b82a04099604e78790831a409a504d78d8080044088204d68267c133c096d04e381008114c3e521ab1054880f043c020c010fb88137e000204db85b486dc2099f04cb0d808004405220f210348831a4099e04d305408135e00d205a901b4805c40a8104d38380839043ad20d690cc0809a438a203890e344133e0e0204410ea082a040682) (ReplayFast.packedGroup 6 0x6ef0d5882a440e7e03c10f00805e4180208e10cbc817c40f360df1035c817fe12f204b883c9c79e41931079f8100808840f3e1b4905a4835240f25072b8db0801c20f2704f103c9833c407821cf105b080bc4014604c083cfc28040402022103cf81cac0dde1ab10e6482a440e2e02cf039f80f041cc21e01038c831643d1201790d8c8700418021e110e0887dc40bfe05930000832643c3205770f3c83b44097d079f85008080402721a5903cf8113a0f4702210558812a41392041906f4824620f3f0717039f839e4363205f283cdc2804040206790d3c8792403720001013c871e43d4107978e6481cfc1cc21b190e0881c2a055f070701e580aba0f2708f10d5881c1c00ce06ee83adc088405721cb90e108308414f21d3903ad41e3e3de203a10227872440f171cc903bf803220f0f07010740828e409021c610eb0811840ba507838f9482da408ee1ab90e6481dfe1cc21ae083bdc129c097d07778d5082602089f03a1022741dce04f2076f8e3c831e20ed7004101a083f6408f2076283b3c21e419b20763803c87ee20ebf070107dc81ee43301075b8100837c4097208d102f880f043c020c010548839c405220757836487a64000105ab81d0816aa0ea7076901dc81a24098203df0ddc41d3e1c82018103a5c2a04050204410f4080ccc0a0705030d8041c6e04420b61002880f043c0205210de481c6a0cd7066b011041cfe0e7e022082d7c2ac4095205af01cc41d1e3952098905dc41d0e039204f0839fc6ac4119203c10e78812a405e2071a839dc33640fb1073782c883c020e67072101dc41cbe33121db906dc41cae0e560717037741cae37a202cf03774179e03a600bf805f8179a0b570a010110816ac0b7219b904dc8792403721eb9075c81bbc35621cc9046480f041cc21cf10370812a406121ae10eec80bc40a32041904e481ae436121fc9070c824e43a120ae10d5c41c4e0cf607d882d5c16ac0e25072783b481a240a0103bb812c81da4157105ab8110816ac05721cb901dd40cee19720351019d81502077703bb0548878040be21b09025c416ae0b4205ab038b80eea0b570a0107e0822e401721bc1040081c2c3f221c1101e08398439921d91079080a440a320de9050c816aa067701c1019d81c8e05021a80838fc7ce41e72073882ddc6ce407c20b38838bc6ac4119203c10e7882d8405e2071682d3c08840a421d9101e08398409521dd90fe4827220bff05ff058c870441cc21cc900338169a0bff0221019c817fc0b7603c10e648232409520e610e788776405e21fc9038dc16bc0a3107178310815840a310713826080bc439e208c901dd41c3e3a7200728385c28041f820d39058c41c1e040202210da482d2409e107038098828c20dff0539049c831c20df70a010100804e434b20cc8837bc3a0439021e39078086b641c7106f3831c868e20ddf1b09030b41bae0dd6093082cdc28e40b3506eb8020808e20dcf1c39061c810e20dbf0c01036f81aba0dc70087008d41abe04420c010ee480f043a42052106e481aba0dbf03c1018c809da0db7061903104185e1ce20de9030b41b4e044206d304e48035c0daf034b025441b4e04420b61002880f043c0205210de481abe024205af820c827220af70a010710868243e920693841c810020acf04a70710416ee0b7605a782d381064044200a3002887804379209c90d8c8178a0b3701a10e30415ce36020531001c815cc3fb1058f838083a0408c21d610cc083c0404621c81010f874020d2f0fd903ec4165e37b20a3082fbc34a417b1068b8540875a41ad2068a8243c7104330106878d4081a1c05021d61020d4167e085e19910e80417ae0e021b010cc88260435421a510f4082a0400820281035082144030219810230817ac08b105a782d38028a0aef0a01010080884083205610d0c815dc35621cc9046480f041cc21cf10e008300407b20b610254870443bb20fe90178818841392059f0d8c81764090e1cd902fb810040232000102cb8376433a21a9882bbc08840aee0621038c831640b5603c10ff487e440a4206970d8c87a640a4e09c90e0c80b640b1e05d902cd415de16c200d1002880f041cc21e010cec827643e320e010de4815dc0ace069282d5c0884095205ab04e486c640af505a785b08034400a203c10730878040a4219d904ec87c641c021bc9028c828040442031904e4837a40b4e0f2102d783a640d5d06cf8150866020d97060b018d41b1e356206a3014841b0e0a8604a7023f41afe0e020e81001f87d0435820f01002480764330106bb8540835a20d6f1ed902c88120409760ed88351c08843a220521028c81b640d4501a78d6c83c020aef02010e0c815dc00010607874083c040c0e01a70e4041ace123203990357c2b64053106ab8de881f440c4106a78020830a20d471d9900884047e1bd20e71014881b24086d060b8d4081a1c0c16028105888106a082f0e810d5087a04082e0a81014081a84132204810e3081644023d05cb83f08172a0d3f1aa1020b8069e1502046100d341a1e1d0206810d4082a0405021c81064081a1c1e01069b8d18828c20d2f05ff028c82c640ac20719031041a4e04420f210d8c82724083205a682b3c7fa43f221ab1016c873640ace05610d0c8165a0d1f0e7106f481b240cfd03a381d1839c20d1702690e3441a1e0b2204808341c088404220ab10254812c413920419048c4061e030e0110833fc14840c6603c1021b419ee15020cd8833bc30041c021dc901e0878043a4205210028837240146056e8339c028c3ca1066f801480a420cd70de904e44199e0f9204d9046c4198e360207e10cc8803640cb20980832fc7d641eb2075904ac8196e085e031a832bc2304170106538dac82d6406b2064f82178042a082f07010d5087a0415020281035080604082d05f782f4817dc0981064b8eac835640ab2010b0cac4191e179203c900f88000c07821fd10ee0800c435e106438110814840c6603c10d8c812a41391063f81ff839c20c770dd104e480f440c6f0e61004c418ce0a42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c5026080bc40cfe1cf106788232410a604f0843bc21dc040108bf84e483da405f108bb806281a9c0b61080f8fa283d140e8a080e845bc058433c20f850459c344408010693834982802115f1e21008840a1e0402022104e48145c1ed21b4505a280a1a115704a90435c080404420291073880f7c1392086b021b4061e3a22052104688061c098104c381108208400de061b06008772407821d210290823441b9204c30260421ae030a0345043580ebe075e1e5081efc08841ed21d45009080f7c16a108a7867c874021147081106a2815141289089f8468879421137024b00a2411ce08e60000844bc1e840fc21e448105c33e4045d08078ee086d8407821e01021b82a440521089381e0834841441085f81e0870040a25088b8f10817a41c4202af01e0834820e5f0a010110876640e5e0f050f5c8388413920867069041cbe0442072f0510834841c8a03c10e78812a40c8a088b04e441cbe14020201011086884348a072f071083484148a03c1073083004108a1ac9010882ac4370a04a90d3086a141ba209c901228217c00e6027900c287114088a0f8504494217e04021e9906228217c0221072f8100808843c420407015c872e40e5e080702c38280418020e0101e0878043a22010101054201e14020279022282114008a03c10730874443f0a020b8200872a40415072f8500808041f0a0785039780614100e03c1010882ac4370a0dd10449c2264173204b08397c08040e5e0b850730808140b0d0407820380882111f1e01002841ebe3f5207af07384222e05721cb90ddc4221e0a820b810441c1c8c0381087f83808012c370206810d4082a0405021aa100e080d4e1a820353043dc0e143301087780c2819c210e70a01029080d8407821e0105b0828240c420f050710421be33121d8506c2421ae044200f101b0813c40b0a04c08157c088416c204a904e481c1c055e00f10f108780414120e208433c0f04095108638d9082f0210bf0e2107d08282415921e010cc280d840241085b803c8261210af07f100e4820c210a70185073841dfe0efe0ce08427c6fa40221084b813c831e2107707010d808720413221de1054080a0407c204410f4082f840a820d41054487144107609808423c11cc00e50843838080d8c3601083f806083c0210770aa10cc0420de1802020501e08398435621a710338839c2092f1b01034086a04150202810d5080704092e09808419c01843d09082f8edc8100210170dd10278876e41015082b81e087002104f0aa9027841e2e0f1602908349c27e40d2508238500834440d09081f8418831c41d0a1d50840dc6c040a820441042082a0400821aa10f188260433220c30840bc2804144202090d044204e14020401034280dfa101f09d1063c8662401c1080b83a381002100f08d10ddc4200e1cc21cf10d4280bc4022204c081d1c37c4074604b883ffc29041c6107fb8542810020fef0e61014241f1e14e2198083f7c3cc43301037f81bf828020ea7075b0e4282f24079201f1064281214110a075302608148407820c0103f781c3e14f2070e83f7c28040fde00850f82834140f8d07ef83f781fce13721e4900dc80ffa0fdf0a0103f1806de01721bc1018287414000507e383f1869240f8d07538100808841fa2075303a483fe406921d4906a481524129201490f24839243782064903fc86924149202490dfc82fe4036e09f083a9c2804044207530293c3c140e0a19b904dc806e43d720eb901ff830043b9203c10e908224406221f910d588148439f20dc90d68814643cf2041904e48149c3f920cc9064c83c64360a02f883a9c28040ea607eb845c802e410020b05018287414000603c10fc8814840e160519020c8149a0ea707530682829e40f8d0753811081f8c05721cb90282824143a7201050f02838140c0a1a050502801cc0ea60c01010280f041cc208d1066883a240d1203b9039081fac03a60691025c41fae38c2059b04d081f9e13a21c0483f1c1f1c0bf70c050202817ea0fbf03c1060041f1e0f8e07db84028001404921ff902fd41f1e14020201011081c5c0e920ff901a4875241a92054904a4805241c92064903fc86fe417f209f100db81304068e008302908764406c203c107308780416c21e110d3083144382203f9050486d840be207c703e5c1da43bf200e9068083a84114207d703c9c03dc13120e2106fc8128201ef0a01020080dcc331205f90d0441f1e140207c7050886c8404c200f701ab8050c0dcf1ee1068081884040619f90f2886ee40dce1ef90200879e40f260c990fa482be4341107c7841081f5c1a02072103e3403de0f8600f7041081f2c0faf0a0102bd81f5c080209f902e88288400760ca900fc818820faf0a01041c814440df201610f7c8326201ef0a01050880d5c01ee07d38f70834040c42020301d083be419321e79037c83b441c4100f78dc4802ec03a600f703e7c0d6c092201de83e5c34040f8f1b8900a741f0e14020ba90d908208402a219e100b0817440a22040080dbc3f44036e0769034483402036f00a305b080f04112203110ca883a24036e0a1103a0834040e42014e80dbc208436420689068080984036d07ab854081d9a0e2f1b09038b41e4e1c420a210d7c8188416120af903c94169e38a219808369c2d8407821cf8838bc1c6c04020221005087c841af20717017c417ee040200010600838043b9206df01e0878043a4205210e7c801441b9205fa838dc0e840e3604c1016780be41bd206d3035c8169a0e3700a305b081c6c07821cf903d541efe35c21ab883ddc33e409f2198083cfc72440211075b8500808040b56075b03cf823e401f203a10f9481ede3ef207b3814881ebe073e1f7083cfc08040f3e0f790e2481de43d3206ef0e6481cfc1cc20e190eec81eae0d721fc883d3c6de436e1057785bc80de4330105938ebc812820f2f07010494814a43301079f83cf86f0410020797022741e7e0402022103cf802841af201b9003381c5e059e1cc9038b839840e321c11058c41e7e0442079f0cdc879240af2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97f86c8825fa145f04890d9c82a0407c20e410e4082ce414350a2b8dbc8158a144f1ab1054880f043c0204e1037487dc4034a1b790fd44288e127609c8850fc6ac4119203c10e788359404220ab1017881acc0a320cc102584286e0e020e810dc480d6c142f1c610ee281ea40ba50a138744831021117022104e4812a4379203c10f008148400a203cb046581304111604068361c1b0c08ed0a0f82b28260214171b010d50866c40d6209808503c6c0435420cd904c081bc40fb10a03815c86594138509f385008279c12ca0f05033c81c1434f201650f3287ae41cca06650d32815e413e609ff85328099414121e010548811da13e70f2504fb87ca40cfe02210489814cc35621cc90cd28271c07820e610e9082ea438ca06e10dc2812a4086e1a610eec8269415c209c904b38386400ca04f10fd2827cc0f0704c10cb481e0a13e70fd10d0c87f2413e609fb86328119410ca0fa506dc86e9419420ba5024081a8412620a810020821e40472063904cb414ce040202910738813ac188a0437004c80f041cc21fe90d3880b64183206708489c08040242051907e88244c05220c4505a2874a43d320437047780f0406220fa08489c088435621cc9054886694138e03c10730878043a420ba90cbc812a434c20c510fb8817c4134a09c904b38386432d200650278820c409721fa507d2825e40f4a1ba5065080dc4174a1f790240815440d42093105408010410f20239031c8244a13ef022100bc87ca40402022104fb814cc05220e71062286d141ed20de90278823c419e203c10e7880e943b4a0fe906d28169405b105338e6482324334a0e610e788748407d21a610d4280bc4134a09670299427de04020dd905a286a94052207b70d5880f0409c208e100d287a9413a105338110813c417d205190088873643d32053284f9c77441ba109e784f3811da0d6706b305004279e356209e701e0870040a1509ef8752831c209d702210148839c43a5204ea84f5c08841ed2067084f3c280404021ab105488232407821e010e78870043ee20fe904528273c375207c5020086f140d49093384998080405220563062287dc4114a1e0105524278e38b209c884cfc080404421b7102b182064354a05e104cf4137e14021fa90db886f1409bd09df8110837a4183209c902c28146213b709cf0fd4812cc154909d78d90826fe0b8e02a484d5c26ac0d1209be84e9c36a4014909cf8e5280462136f0b690f9486dc20937020106528126a137f09bf04db4272e034204a48499c6ac4119203c10e78870041fd2093283d9c76640a2d0933810080464114a0933062281eca138f02010548823243c021cf10fb883fa4114a07c50db84270e1b52078284dfc26fc14c20b2484dfc26fc14c2032484dfc26bc14c2082105e0810841a4a0df10051826ee16c20051049080f043c021d2103f483804064204be84cfc267c014906ab835582d8400a2063f01e08780435620e010de480a4408d702010110811dc08d509b784db82984044909b785308171a1367072104f8426be14c21d2484d1c20040842006701df81aaa133f04f10da2819c213570bc901e4807c40a3e09a704d581cce0e660a0484d5c080413560d01048082ae40e72052304cf426ae135609a3039087ce213570721012c4268e134600510f00838040e4209f10f9280ffa134f0f25039081c9213470a0104cf8171c0d5603050e828004c3649099f8112814040d55051f8f4480b240e820b250192874941a4a051e82bbc15dc0e01099b86308225a132f037106508149213271fa902b183ea40001098b85a88262c3f51098f8218824943ca21b7104c5c04943a421e2483ddc1eec0e010987871286c8417b109838762825fe08d21ac084bdc31841cb1097786a08150415121c510421425ce026206250d1282a04050203e1022080604144a0137838086c041a82054101a880624026d096f82e386c840449063f85b08014407821e010d58838040c7d0463823186ca203b70a01078281c141d7201da84b5c17243f9109678554870941f41061f850080804184a0425047c803e40c421f79030f82d820fff1a5104128010406820851001281ffa12c706410d2081ffa12bf04410ea082a0406820e4105a08122a0b1705c902c54256e12ae1b8105c0866843882002684abc1a0435020a8101408390439020c8103c34254e082e060b04a7c10bc005506c785b08014407821e010d5881b1c12971bc9025b424ee044204c10090876640bd2196901488188415221f610f00824ea128f05210178818cc07821cf10f4c8151a1287022100bc80c640c8604c0849fc088416c204a9025b80fcc13920a910401825a43c0202e1049dc17c43f890937806486ae416e20fc48499c280404021ba903e281004378a0bc48497c080404420f690dcc819c212571a11017080322050f04a901434249e115603c1029082344098201210f2882d4405c21f6101694248e3ee204be848fc1fa43ee2091b81e08245e3c020a9102a54244e194203c48487c088402f20852826fc7384080104bf8100812fc09bd090b85b480002096f02210148812dc1ce10907829080bc40c6603c10e78800a41b52054784648151a120701d10ee283c020b470dc502d140b4e04420621020382d841ed202d2802dc3c440702005a81f7c1d84063203ee847fc7604370108fb85b080f043fd108f7800082314030a04f0828fc2f0400de051f0310423ce14a200810698423be044209c90088812a407821d1080f9c07cc0b8908eb8ce28260211cf09c503584238e3db20f00846fc182437e105978298804c4038a0596846dc7b140fb108d782348234e1d8a07888231c3a040a6206c50d6282b14058a1cc506628118a0e070a8103814233e344206208465c34840a42003b8510868840241089381ff8186c18021a210449422ce10ce09c882bdc28040a42036101e08780438020c01050486d8400de057b051081314195208b3001d4200e3992080304644231e1cc21a8500884230e1322083b014087a040a0508538100808843b32) (ReplayFast.packedGroup 6 0x2390ff84222e3612088a857bc1f640e2a19808579c71c433010aef82208210415020041043c808e40de504838740814c4012a04830f8a4051e1336014700944120e1fe20469050a835a41e2a0a810020811043812048304bb42b9e0e020ae7074042bae0e2a024103ec42b9e362a0b15018a874540cb708490d908196a15c71c51079842b7e33920d1500ac42b6e083201208011c1c0400461b00856bc1c0435421e81054080a040d0201810dc082b4e070219808567c37c40a290acb8f7083c02158f0c31048a804521587070100088390401620d690f0a8660438a20e15079880e040c290abf8380839041ad219810e288285215770aa102d34118e342a0462855bc3884144205f904c480dba04571b010340816c4150200410d5082cc4045609808559c31843c890aaf8424866441b6101a78740875a41ad21c8101348069c14290aab802083f620d2f0041034b42a9e1d0205310e40804c41e02021505184292e17620b31054080104354205b1052540abe382a1de880ffc04440c4201ff0e884051e028e06808143c7ca40e4907b38fa282a4a11170a01044583c140cf21e4900dc8305409d704eb03d94222e0442088b014386fe417f202ae81d1c1bc40d61088b823f8019a050f0287044542a6e1e020415040a400ee002a07d883d9c08841a420a0901e087804152203610148839c40f6604c08157c1c1c11e200f1067880f043c021cf105b080abc141202f1001d818820d1704c9011481604186200c502a88202e1dca0ce08445c11fc05220e7101108243c1116080b028b41cbe11661ab08275c3484141203c10f00812a41522036102758048205a702d303108048406960b608143c088408fe02910738874a4050e088b0405c0f041ed200fe8239c08843fca0fe503f280ae439721965028287084184209050e9c804143c0a0e0503028681437ca0be501f28779411860473040586ee43612072e8405c08043e8a1b09040586ee208e70ba90d848080408e61f45034582a6c07460a048345c0804377203a30468817c4140a03c10f008700411c20a910349839c4164a0c69036483ea43dd21ee50425811a4380a1df907f880ccc0d1604408239c11cc0401080b85008080411a2095102f88191407820e610f00873c438021b8506f2803c4152203610722839c402420e210510806140d92080a8551c282436c20a9f871082884116f08b7050041cbe040208d102f880f043c020c0103978000208e71bb90468817c407821e01060082a4408e50a9b8fe28234407821c0103498098416490a97850087dc4141207fb8db887ea41c420a21074281fea0927020103f486ac40925072f8100803c41522036101488048409820b450397813c2152709f3050142a1e18d206b08461c0ee413860a0503b481ccc361208c28423c20ec023508c384618211c150e05e5028186a843d020417054080a0433ca06a100c08264409021c610e5080adc13ca01c900fb42a1e150e1fc48545c255c021502b7838080adc1d010a878100823440be2064501e08780439e21c010600835941522036100f280a441ce204c1005486cc40b0e1aa9036482a0c3dca1b89054382a2a151f0d91002f4211e3dd208470d5487f1411a205f1032280f043c021cf106b282a4406c201e50148839c4098200a9036486cc43dca1b89054782a2e164a0d9101308017a118708470d548230c3dd20a8b01e08359437121fc502f8819143c021cf1054880d8403ca0291073881304015206c90d9887b94151e0b25008d8098410750a8f8cf08058415ca0ee503728194435ca0027045dc042c0f4208ba8461c6e2411850a8b846887f1211871fc50468817c40c8a03c10f00873c438020d65054880d8403ca0291073881304015206c90d9887b9415060a8705928046c04c208c28543c28040b460071077281b940eca1ee90d728079c0f42010b0328816c4004e004106148031215070a01078482b92108f1fc50468817c407821e01060082a44108d035381a981c020b4705a305004273e1d020a77032780d6c120709030e304193e0d420c81054080a0435421a8103274270e138603a2826fc080414fe000106008380407821e010ff481fa4020208a5026f8273a14ff020104ed839c40f5e08c90172873c41fd209ce84edc08041f521b9904ed4248e35620a9101e08780438020c010491429ee05160a0081d1c280404020df10ddc80e8c11a205f1009280f043c021d210e008300435921da50dc2803c406c21e2500398048409820185036483ea437320dd1027887ea43ef20df9020087d2439ca0ce50272429de390209910539c2a04050206810f408193a14df08c10531429ae13621d308533c25a416a10a63838086e241a52011b0e40826443bc20a81014080f840d021e8105f0810bc00c70b81003181b0a14bf0681021182a043ae20d70852dc1c0410920b810dc080a84138219808521c290c36010a578154813c20cb708c103c48122415820a81014086a843502065a8361c3604330108ff847f86c0214570a010782869e41d720665079286e941f4a1d7907a28128418a20e61047280a1439920a2a8501c0884140606c282a1c1c041d02035b0e30826de0b221f11015941b0e0d8609b702a14294e12fe0a3f824486ce4150203e10720872041672078682a1c11dc0a861ab10e6482a4407820e610f00830040dc21ae1037487dc415c20a3e83e3c36040f8d09b7850083ae40cca09b6847fc122415820a81014086a84350209810217823fa136f04770548878040dd21f710dbc826da0d870a01036183c140cf2047705488780414120a4f8344868221497042f044b4291e36021aa1031482604338a1d8100724290e3542062904c087604338a1f6484f7c0f041cc20f650628827ba147f0a010f94836a416d204bf03db804240eca19d10dbc4118e1d021b6505b280d943aca0462851dc2f4403490a37820887682052f02010110828cc1ce20291049386d14168a02968519c088435620a91046480f043c021cf105b0817c405e200a305a8825a40241))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7300c042dee3562092301e087004094d0723856081c8c02150b77829080d8407821e010e00830043ee20b738253812fa16970255029082d2c06c10157838081d3c02ae033285b7c3b4438a908fb8500808043e0a0139062a8188411f602d885b5c200400ce03bf031042d9e1d4a1e84826fc088402f21b4501478145a14770e61051d40a5e0442062105b08014407821e010d5886f2405221d29014b8272202af0ff10ea080d0416821c61024081ea43b8a01570cc0424ce126604de85b1c2984178109af8792834a4135d0b5f8592834a407710b5b8f7881aaa16af07010d80814c41022001103058285c0b36042f0350824c419020a81002080a041c820879066c81d9c16620a95022a801e4132a0b2b0e80825043342198104c087c4406621d31076482154392a1ec8840fc207c14010b53810086c643d32022f82038262e335200008597c0804044207490da482d2406921d4906a48152412921e490de082924389200550dfc82fe411420b2f04c5829840d1208210680834a4161d098b84c5808bc072a0b4f04f8805fc10be1ee905518208436420b528551c0544072601c7034982a8c3c020361009082a7c07820b61031087d8403c20b510cf08191439e201e4854fc34843b820a9e80e3c7004064203c10e908148411a2092100e342d4e142202e705a981a4406ae085b87f880ccc3f2a04410540821e419b2085a85a9c0e4c16a502e784d080b9a16a71e2905a9839040ed60a81024a81a0416a208d102f880f043c020b6101b0818840626012085a9c28040e021b0105a182a0435420879066c81d9c00f2049504ca82d44351203850468817c40c8a09810cc080f043c021cf101188124438020b6101b0839140802062102608048406fe1b3103c880c4c3942022b04b1405fe0e0205e10e6083d041ac20ba1041086c843dd200f3054781a040b621a81034882a0400820281072086a843f0201c10125807ec0aa21ca103f881a540c020385059586604009207808117c3404161e08a7845383d041a5208208453c2d1c1365098b8590834043c5201a1058782ea413660df104c542cbe1d020fd1043d82cbc13420081045382c84045d08a7858d82d1c13e208a70117c06841a0108a7838086c041d02081101ca80b6c00420d510f7480b9c1042054500a887d440f2a0f9505408010405020e410d5087e043c621a81060880904330202a70453808bc334207810300805fc1301087b8e6083d0416660ba104108340416420b4f04f886c8410f50b4f80f8837c40e0e08f1007882d2e07821e010e0082a5e094e0a96843dc1c043dd200f30340816c435020a81002080a041c821aa10fc08070406a602c70db4872840fe20601012581f840aa20781043d81a52165f1e29059740e4e0bf2020685a3c07c41645085f864281c1c1116085f047842d0e08820332858dc2ea41636023706808222c03e21b2104f842c6e10420151058d827c413660e81040881eec1c820a810fa88151405120b948597c3a0410220b2f068082c84168607ab85d48222c03e209f10d9081eec0f560e41014482a043ea2054485a1c3a0410560a1105a181c1c111608f101e087004094e09f10f7482d1c04c20e9501c942d0e1d021c8500f88321413e20b47074a82d0c0d22035685a3c1d9c15020681022081dac168e07638d2887a040082028107ec87a540ec5076b8e0481dac3b290b47838080d4c058e03f103f886e04170206010e2081b3a16870e81024a83a5416a202db0468817c432c203c10f0082d8406c20621009081e440626056103408358415020c61059fc69041a61082b838086c041d020811041080544163609f10415872140f5602890010835440a8a1f5103ca86e541502004101a08390435420879066c87e043a8200790175826543512038500d8826043302023103c041eae1d02081105ca80b6c3ea20e9503d5420ae0e0e088b0478820ac0d250b1b80f882c7a165f039503af82cbc164e0b1b059dc72140a060b2304f841d7e175202370410805441366098b80f8815dc38121d95002080d041fb20479003c87ee4132a049500c88262a046f011b011b81d7a16370b2f0151c2c9c054608810e5082cdc02361c810ef082a0407c2044105f080b1c13e201f106f882c6a058f02c701a942cde1042015100fd40a8e1d02081103508365415020595043c83364390207670cca801e402360e9504ca83d4432c202a307f8827c216670de10e6083d0417420a63041042cbe3f4201950300878a403420b2702178053c025f1f01008d83b843902023b0540804ba164f0e81040886a8434a21e81054080104050206a10fa883f643d2a09910440801e4023600210fdc83a541ea10b0f850b82c3c164d0157838083a040da21e9107808055c0d290b278217807a4029d0b0f8587827c403e2042f058b8166c0d420931064082a040082028107208690419b21c81059886a5435020a95059187e840c021e2900d081b2c17420df1059380dc419420ec9059786584089e03a10d5882a44119205db01e08780439e20b6102f880bc40c420b51018981254192207d90d9882cac3a610b2f8740814c410220f01059781c041d0202a10cc882cac33020a070e2080a54044d0b2f8e988725402290b2b838086c04054219910cc08325413010b2783b381254164e0b5102f8878041522044e8593c0e840bb50b2386f882c7e163603d7805180f5c0e0d0b1b838380a8c01e20cf10f00873c40be202f100c542c3e0a060b0e858bc178439821ca506b082e840c9e017b80bd871821627026100474285e0e020e810d5087a041502028103508060413220a170240405ee1342017a8587c2c3c1c820a8103508166a161f026101a98750406820b4102cd4123e112a048e8585c1a84150206410d2082c1e14820c4080cdc066c12c50b03810086a941771085381108249c02f2093b0429818ca127f0221049d824fc139207610ce480b4a15ff1ab1046480f0439e202f10090824fc0981092781108249c095e01870519822ca13270993010042bee0082) (ReplayFast.packedGroup 6 0xb568595c15540f92012085abc088416a21ea5024a825a40caa0bbf0648878a403420ba90d9882d5c082e00bf01b8832840d421d310540866441c820b2b050341e7e0442017903cf4150e17620b310540801041c821c810498815dc0a85079f83cf879420f6f0fd1057081edc118d058b8fd08162a118f0b510f2881e7c144f022100bc825a402420c910fd0804420f3f079f011041ede0742022100f481edc17cf0b510f28825a40f3f06b904e441ede04420bbf01d5c048407561b7902ea8272402b21ea503db81e7c150608db8e48801c20f6f02010fa28069416d207b683cfc080400021c91060781e7c00e21bd505ea86a6217af02010110870043f0a010101e0839843c021dc10d58874440a4209d9070086f2405220e71064887664139219a906f4800043d320111073c868441506007085ffc28041f8207c10038418be3632062e8583c70240302004101408214407aa0b0683d9c1ecc04010a93854980002177f0b8f05e182eec177e0bff0491c2f043a4a092305eb42ffe17fe091784b287754122e08db0d5880f0416c2091e85ffc280417fe0fd10090832441baa05550590806540baa0be702dc8135402ca1e65046a803543eaa0e65075c819940af20beb0537808dc023619d50e408264406320a81014082d440d021e81021780c3c1eaa08db039786ac4179e1ea501e081ebc144e0d65055880a64118d0be785f382f8c178f08db048b42f8e03aa0ed5036a875641ab21ad5056a8140414de0237008d8656439020991030b82a0405020be302ac42f9e14021ab1054880f043c0203a5010882ac416c209d50fb887ea417ee062700ea81f041a720ed5036a875641ab21ad5056a81404046e08b1008d82f9c0ab10447821786e020c4f0a01048b8189c096208b1048c82a640d92044685ffc280403d20bff060bc07541f8207c1069c87b541daa06d50eac8356435aa0ad50182874141826050106948305c0aa61ab1054880f043c0203a5055887dc4073208b10fd481b24178e0a2702aa8277a182f055902ad8273e35621cc9054880f041cc21e010f08870443ee21b710fd48249416d202d500018303c374a1c790cac8273c39a90c13859081a2402410c0f81d08768416320cc10f3c4156e040202210148839c40ab61b710fd48264c1f5208370ea28335409710bff850082fec14770e71046d8245c0cf21a790332828ec3f52055b82ad81fa21477020107d48080408ee00010102828ec181702210102820dc1cc21d450da28334413a10bfb850086ac4152203c10f008300411c20d65055882d843ee21b710fd48247c09aa01650f328235401aa1f550732819940af20beb01ca86e241a520bfb07aa8302c1f320a2b05ff4302e16d2079b0603c1954142e042f0601c255c061d0bff83cd8195217f70201014c8242c118f020107d480b941a11091f805182f2c19221e51048f80b841a2a0620846dc0a441ce206c906f4810dc078207e90fd48264c040a07550ee48236c1cc21cf10e9086d543e320b5506e48231a0c4f076103978189c0c410bf7850086f14178d09df8d5882a44334a03c10f0087484074a0ab1025487dc4134a08b101cc8277c3f5204f101aa82f1a17e70da905f7c2da40211056383f48158a17d70a010782819e41e4a0b21013242efe1a420a09072280f043c021cf1060082efa17cf1c8104c882a0405020be3834087a0417bf042f018742f6e14e6064f023f82e0a088f0a01010086ac4152203c10f008700418021f7102238100217af1d25048bc0884122e1ab101e082d84095200a305e5832443ca202e10cb482f4e0c4204db868a8272208ff1de1053b80f8417c205768355c1aac08fe063e848bc0a441ce2091701108136c132607e901e082d84086e1d4505e54136e04420e01041b878043a8a005105e542eee11a207df05dd42f3e04421ab1054880f043c0204a902f8827243a8a0b50848fc088435620a9101e087804095205f104e4865a40ce5072f81108185c0632072e8491c248c0aa5047f859081aac08fe0b61002880f043c0207e907008264a12670195049942f2e01460b508355c2c840796088a8463c280404420de9030b8272409621d99045881464378a055500ca86552122f091701004236e140202210600808143b9203c10730874840fd21ab104ec837243f520291054c80a643aaa0e9906f4816cc19210bc3850082f0c18020205070080f041cc21e0103f487704356209d9008086dc43f5208db01488231c0d5601610cf082dc4153204008463c28040cca057902a982b941aaa1af085e1c2804178608db0463819940af20bcb048f82f3a10cf08670d5842e4e16420b92848fc247c09b50bcf810080004122f049307d480f043f5209170fb842f2e1ce207af0d5880f04074a0d65010882ac414c20bca84e7c6e24139d0bcb80b08678402420c9102aa8065415ca0bc7048c87ec409610bc7810080b9432a908c7846382f1a11b70a0107e081f0435e108c7811081aac02c20121064887e843422092301488264c0dca1d99046380a12178f092307384095e044219e1012b83da412aa0bc6812bc39c40f5e1ab105488064407821e0104708359409520a0900aa83c940aee1c0900c08010405021e5507ec87a040c4a0ae50d80808840a62041904e48395414621a31012b8260415d2079b032a83e64034208da812bc668404ad0bc786e886e14078207e90d588264a17871b6100f28780439e20bbf85488695417150bbb82f8804943c021d2105488789417150bb7849287de20417070104ab8105c017e06a1049883204150200410140839043f021e3106088082c33021c410230874040b3e02330dc8805ba04171f11010542ece04021e9903e283322175f1aa9000042eae3d02041701408264402350ba7852a801c21747069305cb42e7e0d42018104c88046c0f0d0b9b83a287a8215670e89055942e5e1e820b9383a08222a171f052101b080bc407821e010e78830043ee208c905c5c264c1ce10b87853d8264a17070a6f0dd282dfe38c202b70240429ce1c82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1aa100e080c8a198707010d8083a04196e0d41022082a041c8200b10d50866041302038904e081e241e620d51004080b6a14bf0d81052f82e02197f0489056082a0405020e410d5086a0414b50cbb8460801241b020053802982e02196f1b01024487b04150203410d5087504064501e385008100403c60d888639c6c2418ad0c9b864d831ca19670e8102988204437e202db0fa8826d4012a0a81055f4327e193e0e808657c32ac15021d71035a8290c04620aa10443432ae0e020681024482e041b8207888269c1c041d020e410eb8818a43ad20d6900da8134c330206b5013487ad438a20381021d8285414a20eb48653c7c2435310377838083a04009619810e2880e0406ee008101c54211e0ed208468651c75c40d6a0a42864fc00841aa20780864dc2ea41116096e8429c714410a50c97855081502192703810fc44184e37120c3e852dc6c0417020a5b03094322e098203ef009042b4e17021b81011882b4a1007068704bd4323e0442093f0d328323c119208030e78805e405e20c8b02604323e05220907001481304024208ef0110805e41ed2080307384322e044208ef0ecc865a4190f029101d7c0ebc15210c8382f88794218ff0a010f8486ad2055f02010d548094400020c7b06d483d14156a04910157431ee0e020e410d208660408c20d308441c220c0d2900178f748005a18ef0a01016c822943e1205a485b7c2dbc14010547829080bc407821cf102a342dbe05b20b6f008c431ce1752088b04df421fe14020201047c803e4056a1cb5060280014196a04b5045a821fc0b971f3900f88317a10ff087f02ebc03a4113601450442824e418ae0187057f80f041ce204a902eb421fe03d21ee9042486c8410fe05210ec880bc407820e610e7880e94042204a90d70823240b960c6f82eb800a40d721ab882ebc088407be09c882e5c39c405f2088501d0802d4096207e102e5421fe044204c10090821fc117f0b61002880f043c021ab1063586f2407420319045f421fe0442087f018c816140bd200b50635818840fc203c102b080e94042204a902088172a10ff087f0631c12a4013203c1073086ac418c61a7101d08035c0bad087f811080fbc139200b5063582fa402a6087e8635c08840e6a0521063181304005219690d5c42a0e083219c9031082a0c13c20070843fc08840242056f04b487cd418f207a1043f4319e0242056f04f54172e0496014501b88172c090f0029035c86ae43ca2016b80b586b820b97022104e4871640b9607bb072082a043ba206810caa8266c0f461f3482e5c1c040a62097704b981104108201c1051882a04008202810d9a8390435420b310d40874c40b960cb902434226e01d2089a8459c22cc11a1087f879a8318410fd0c63839a874440a4204c10631804420f7f1cc9057f83984005206b903df4318e05c21a1106704315e07420c5701484317e3ef207e90fb88789407821e010e9082d840952036100928131a124f0927062b8113a07df03ef011041a6e0a621d31076486cd40d350c5b8e18828c218af02210d588232407821cf105b0812a405e204c101f78048218a71b09049fc24fc07420926849fc0a440c661ab102608048407820b610254824fa189f1b010f8881644166a03350625c05c40189094b838086c041702004b03408660415020aa103bb42f5e1116075105d18700402020bd701e0878043562094a8029c6a0400a6078882ebc27ac05f10723823481c8c0f11047b81108061c32d21e508449c38841126047a8447c223c0795085385448008a124f092704298243c0bad0c2f808080144185d0c4781108234412a203c10730812a43bb209c904b5c786412d50c438d588732407820e610d64869841592058a861fc1da4187d02978110823dc052e09c8861fc7ba4151d010f8110865a43a6a010f06484093e1ca2024e8347c0484074f02f101d381a3a187702010051836840b42063f0364837a400021d290203430be07960c2e861bc06443ef10c3386f88028c1b4205a1073880144080e1e01070082a4a185f04a704454118e1d020531069a8118a18570f010518814d40b2d0c278110830043b9203c10e90814841b920c2682ddc0884356208c901e0873c4095202f10613c2cac139109db8100808841bb201c9055480b54000205170d54824d41f5206c90cd48276c0782055904e482ea43fd207e902908234408d20099016c87de41cc21ba1009a878d41c6a0551051a8146432b20cd50e7281e441d8a04b904d081254184e01d10060818d40b7607108613c6c041d0206f7054086ec4076e09810d2887a04008202810d1a826441c720f0083f7c1c04044205310600808141c021dc901e0839843c021d2104788148411a20045051a83344046a1c3506e480f0c13921c5903e4813643a8a0de905df8307e0a3204f1025c8156417521b3106608339403920c6502348656416ae066703a283b1413420c350e58831e403220c1f03888012418460a81021a82054146208350312801040502003500c081fba184707010720802c40fdd0c1f8298812243faa0a810020804c418370fd504efc2054146103c38110805e43c3203450278812e406aa09788503c176c01460b61031f80f0411e208f68549c080433520a92814bc080401460da102d080a5c1316063e84f9c080404420933028587004020203c10f00823c435620e010de480a441ce208f704e4866a413e60000847bc080404421d29047b41ede140205b90782819e40e0a1a79026a839941d7206650d32815e40f6e0a0702c986e2417f5059387cc86e940caa0fa503cd83d140b250bfb811082fec02f2058b003280f0c032a07d505df82f8e14c21b7881e1c07a414c21d250dbc834a4177e0c078db88105c0c161a19021780c6c33aa1b19060382194082203c305d9879e2180f075b06e842fee044209c90110807a414c21d250dbc82fec1a52096905f48106413a20c0707aa42d5e09b20da48503c08841472079f04e48281c16ae00650fd08010c144e0b508503c3e6416a21ea5032a42d5e0a86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a102f14351e39820c7286a1c3a0401020e9503ec4073e0e021b0105318046c0eb21c8104c8877841502028101f081a043d020be10dc082e0407021d8100e7434fe02360a1a8481c3a043712001b008d8240a17470201011080d5400320ba3069580f0438021da507b28238409520b9b03a28155c14121e010078813c415521e1900008272405ca07c90f3a434ae1a4208f10290834ac34110d3b8198878a41d910acb829a83c02107f083f0388434de1d020d370d04872840bf21d31031087b6415950d378740826840b120d310310839d432c20f00863fc6d5433b20c7f0d4c434ce0c8203d5054080a040d02018103cb800aa0acf05670509420be160e05678094839d4101106db813c81d0a169702790e3c86a621a471991012f82e02062f07a1018b4344e39820d13030d41dde0eee0d228695c13c43c320d2a85d1c006417450b778f9482ddc1a5e0b4a83bbc6c0417620a4b0540876040eed0b4b85a5828040db604a702b3828843952082e836dc088438020101019080f043c021d210478873e4379209210278813641392002902e4809543f920fc9036d42d2e04421e190695868240ace0675008080c843c021d210de4824841392062103e486f8416950d2f86908391407821cf10e008300434aa0b728695c2c2437d2040b012a406fe36021aa100df42e8e18020205070080f041cc21e0106908334402021c3503a28155a17370f65047082e6a0aaf0a0105108205c3d4206930ce88078a17af0f4105eb83d040aae0ba28693c2ea436420b9705ec4348e0fc20db0868fc3184142503cf86308284c34820a81034080c2c3c8a0ba90dd080f3a1a370329000040f3e0fe201c9071083484079e0a44868bc6c040fc2099b03408097c15021db500b740fae06aa001901f54344e07de04c08687c080404421b4905a480d243a921c49002a86fe417f2014e8355c0f2c0d56092101b5c0dac094d0d0b8059838a2139f0c67073842c2e164a0f410239433de1976005a8505c6c0437020681054086a8411d60a0a8231c3a040a621b6505b281b14358a0ac501628341406ca1d650faa8692434ea0433023142cfe15020b3e82d7c16bc044108278413807c419ee0b2100ca81f54177e07f78dbc87f44123606e8867bc33dc0fdf07ef034481404374a0f99016a87354124a04310e3c833843ef207f70d7041fbe0402019b023b814bc1ce200010351820dc09be068900e481404374a02d4867bc1a24120e053b0280833dc0336052f02a5839c4078206a30fe8823440fde055b8dbc8156a03371ab10e6480f041cc200030d7082fca0d4702010110814bc0a9602910227811dc07820001035183da4106d07ef81008088418860559023482edc0a96029107388113c08ee03c10054831a432b2000103f482344040a0837073086d1409be0f690ea286d54146a0a7500e481464097202d5009a8339419aa02d9063b87de439620da503f78123e03221b8904d08005410ea1c610350824c41502004105058308c3f02048e85dbc6ac4399203c107308000c07d21c25029b433de040202210fa2833dc14ff02910d5887324334a03c107308748407b21ac9025482754176a1a6106f286b84134a00c9008481ae404ea043106798145c139203b5053f81a6417aa04f100ac86a6416061a1903e4811d415921c74867bc0884015203a100148656419e60a7f04ed86ac439920a910cd280f041cc21e010e908138407b2084507b282384095205170f08837943ee209a504e481a6409e20b6f051c833da16df020105b782ee405ca0bb6867bc2b4419ee0745037b831d403361e290e6a87a940edd019b81008066c05b21cb1017287a8439aa059b00d082c2a03370475009a86a640a321c7903c8873540b3601a100cd4258e15020962837bc24d40f9202d9009a8146213b702010110814bc0a960e7101e0831a433521b9900c283ea4112207e9047882344139202d905b7813c43ef2009906e480724026a1e35066a839843a4202d5028c812e4146a03d10ee481e44092a0dd10e728276c371209a1043a801d438c206a1049882a0400820597037b87ed4018201d1020a83ed412890cf386798152c07821fd10dbc8124a19e71ab1054880f043c020ab1025481ba419e61b7904e781562104f1b2503938209c15df06890dc481402104f08270e4282f2407920c850d4880ffc0006020501e08398411221f910f8c80984151e005f02ac865640ea60d038660868643cf20399048487682104f0689028087ba404c201570e6a8341c3f4205e703da4341e1a0e1ab10e648669407820e610e90812a406121ae104d28209c0f6a0d030084803240aa20c6502188150405aa037105774209e04420d030084803240d72043104e487424376a08268683c0a441a0703a1002f8656219ff0a1105b14192e089e052f0325433ee1b520516867bc0724124a04f10fbc86ed40d3201a48621c14bc35621cc901e083984156204a905da8776419e605c90f0c800a40a321fc90432814e4076a0c428679c08840e7e09c90d0c837a40731064786428191a07a703d301004017e1182005e8677c08040442090702608048419c605c9020c82724095203c10d5880f4e05220e7106d480f4a19d70b510f288339e33f206b905e9419ae05220e710014819aa12971b0103d08042c06461db502c08252a08cf02910014836a408cd0ce38260817240d5d0063803181c02061707a1018541f1e0e021b010eda87604338a0a0b03e387e22084f07010e4087784150203e1024482f84084e0788866fc212414b50cdb84248664412970b810d4080a040382054106a0871441295065782c08195a19af0a8106444334e09821be10260804840b92041902b08101a199f0e8901874332e08d20cb703c4405ce1c520d5100b94331e0e020cbb066341a9e1092031b03f0816c40d4e0db48059c087c0c51005b83808016c01661ac08663c66041c820a81034080c3a0d77033307f8811040d761c68821fc1c041c820629021f40f6e0b6a19b501ed40c8e360206810d4082a040502) (ReplayFast.packedGroup 6 0x8a10540801040502034101f086e9406e20ca1035082ec40b6a0c0d078a87a040c4a040d0ef082034085e02690740814c415ce0ba103f081a6c3a621b350f6c828c41e0208550006875843fea0ff503fa41bee08e20323037d8288e17520a2305908125a1447088b024bc26cc1a01032383b4803a43bf20d01045083a841642088b01c9807ec0e0e1bf5047881e8e07820252837dc1bec334a1d2104d281c1c1baa1fa10590806540c020d010f748343c0bcf026104238179a0df7024705d080a0c1baa1fa10590806540c020d010f748343c021f0a6f036540a0e050603c105b081c1c01e20cf10f00873c40be202f105a88794402421f610513412de1402020102f982fd411f200f9015a865d407ea1df50fba837d4180a0005025b828ca18370531041a8306a003f0847008d8007c0a0504b786ea87e84164205d5027a822d40e72024b00a286e9406e20ca1040380a441ce202470014802d40fc204b701e081fa4021e1f7906928171c3e72001b046087ba4170104b78110812a40cd604b704e487cd43a8a0c61052582d443a6205f10d988780406c20c908403c088435620a9101e08780416c204a904ea817c43ca206b90cfc82f3c100d05f3850080804190e05f5009c8315434b219f504fa807d401ea1ef50682820141dea06f504ba817cc14b206fb051981e8c35621cc905488232407820e610f00873c416c2032283d1c088405220e710014837a40f4609c901e086f243a22052104688780400a2081a837dc6bd41466022106ea87e8416420195057a82ae40f4206fb008780f041aca02f505b0812a4092e04b70148839c4005206710ea282d4412a205f10322839843c021cf10d4280d8403ca0c9100888136e1cf209e10572801c2021f02210ee086ac411a2029107388794416a2002900874125e39920a910464839843c021cf1024b41bee064a0a6f06948254c07761ba50e7a810c4131e1e510dbc8191439e20cf482f9c08840742024702f986ac439920a9101e0839843c020b610254870440be206fb0f2882f2c32d204da8643c0884190e090705118351c048e05d50d5882a44179e03c10f00818fc095209d502f8827243ca20adf0513c67e40c410a23851186ac439920a9101e0839843c020b6105134288e05220e7106d4833ec0a2e1bc901e0878043a2208d100288206c127d0a27825486a140be20a26840dc7e843ca20bcb0cfc81884022204d78fb083242190f06b900148321a19f7022104e48751416a20bcf046880a4407820cfa8073c08841baa1fa10590813d400ca0f2500fd82d443ca207690f7483e940d720ca104e4808cc3d4a01a1032a40ebe09520dc901e08748435621dc901e9415fe005202910d588732407820e61037082d8435c21dd90570818841256057e851bc2f9c0241092f851a869c407a2092f05d3c73941ba108ab811082f3c1392029104558026407820e610ee08234413b21e51057282e9a08cf0e010de48119a021f19f9052a87514021d032382548125e350a05f101788289a0e57072b0518868c41aea0d31063d82fc404e5072b838087ac4366a1d310f8883284189e19810e2881a52144f022105e5879440d7219f905138272205a70701074080754362a0b15047a803d43eea08d507ba81dd436ea0b750267824ec1baa1fa1059086a440baa031501ba81da43dd202d303488098410b20907053082b9c3a2a07e10395815d4133607a10685816c40f2200410648830a4366204288395c088413c61e5105a881ae433f2072b052a80a4435620bcf01e0818fc095209d50403c188415be09c88395c1cac1bd206c904038043e080e1e59003841cae1ce2063f0548818843c021e59039542b9e140203a10e4880a4435621cc9054880f041cc21e010e0081b8435c21b6105708042400e2016106fc83c24080102d38169816841b4200a3053086c2416c20051042c80f043c020ae70d588380416a502d3816987454021e057506308125c06461d01018786e84146e085880f9c07cc3ca10a37812380e8439221ab10e6480f041cc202110e08828da092f1b010eda866443a0204970eba86c24048e043101d74043e36120221030b80e9c35620a9101e08780416c204a904ea817c40ce6010f04e482f3c08320adf007340b4e0cb607e1042c8054405a6057501d386c04102209e30f28810c43aea0ca101b88135c06461d010cd08260435420a81035087d441ea2035a826bc6c043b6a04d700c48206a13c708d102f880f043c020c01054880f4a09af02210298802a438620291026b86ac415220a8101e08780402620b610254817c41462067300878278a05a70531018581e841a16068102d880c8c1aea0a810020804c4185202d28267c37840bc21cc107a0815d43a2a0859013087ba4099e07890274823fc0b020052849dc138c18a600a305b08014407821e01047886ac41c021bc90d8480a5e0c7e029701484133e360208d3076287f543d820cb7002080d0418521d4102a08133c02e20db48169c28c438620db48685c31840f420d0b018b40f8e32ea0c528519c088414660291073880f7c07c603c10290823440982012105a88794432d21f61017080b4a07c7022105b0812a41392034501f1824ea146702210d5882324146603c10e7882d84095202f10511408be045e0c57003382a4411921e010e78817c405e20b510f28804843ec219f905b54315e1402020101108315c15fe08f90e5a812d40f7e0cd2857fc080404420c5304ba82bfc19a702910738800a407be09c902548026407820e6102908061c34e201210669827aa15ff0a91057f878040d720c828117c08040d1200a302d08368415720901039c82d8400a2063f01e08780435620e010148836a40052022e86b1c0ffc09720d5f803d83002048f1b0901234356e074202910e648398406121c110d708768402121cd90e8442d4e05220b5307384344e1a2603fe86abc7e841642017486a9c00a41b5209c9034c800021a270c0107008772407821e010e908148400a20dc906894353e04c2097e86a5c351c0bc7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f01077082fc40475024f84508093c1d410c13809581a02088f07010d8082c0406020e8d01b281a341a521d010340816c4150200410d20872041662011b034386a34151a0c410146836c211b70bab021742e7e35421e81054080a04173d081b81008088411461c8d005087c84191a0d79024682234011a1f0d078681c34361a04050ffc81de4161a030d017c86ac439920a91046480f041cc21e010e788300415620b610d7086a1436c205f101788070c1baa1fa105908206c000e090105a887944086219f90e868188419421ba50fb08796407320d0d06308236c08420d2905d58006c1b22044680e1c13040242092b00e18188211470a010100812dc390a0bc901e4807c4190a0485044286a44038e08a305088304c098f05f50086867d413ea01f5007a87bd41a0a0805077a81bd404b20a370d908131c1b1203ef036b817c40c8a1e010e7880d841c8a007681f7c2ae407761b8901f782d443ca204310cfc873d40c4202610da8825dc108e095f028640fbe11a205f101e0878040952036102608048407e603ef057a8043c14b10c13850080804182609d700a1821fe146e04e305fa823e4056a197501fa877d43eea0df50602800140e721f39044d8092c37120145043f823440be203c10f00812a406c204c1009080fcc07de08b50087802d210ff0b510f28867e40c4202610da8825dc108e095f079a4131e3fa206e9067a80f043c021cf1025480d840c8a04c68609c0804044203950609821fc1ff203490ea481524129201490724819240ff21a49012486fe417f209f10744815ec364202e703d1c03a43bf208a10750810c403f603930f2886fd40f4608d0843fc138c0dae0bf50cba80fd43bea1f7506fa87ce411a205f101e08780409520361013080fcc10fd057b8100808841ff203490ea481524129201490724819240ff21a49012486fe417f209f1074486c8405ce04db8074877e411420ea100fd80e4c13120ab701b781e8c1a410c1381008088416c20a3701e083fe406921d4902a48252402920e49032481fe4349202490dfc82fe413e208d10d9087944086208a1007483a2405cd08a382618228c16c20a3701e08352412921fd100a18304c0d3508a385008228c0c8a01030e78833d418260ef5037a800c4072a04da8609c2804150601430633c138c121a0cb500184050e0402022107fc80d243a92054904a4805241c92064903fc8692404921bf905fc8050c13e108a381008088416a21e51035c867e40c421f61068a879640242052101b080f043c0204a90db08272433c20ff901a4875241a92054904a4805241c92064903fc86924049209f105418050e02860d008261c0c94098504db85008080417520a8302fa8043433ea09f500fa803d43dea0d05040283bd40dea0325051b81b5c11a2095102f88191407820e610f00873c41aca04a905da86a1406c20e4500f2815bc0982012101f986bd4366203ef057a829643c1a0317053b816c435020041014087ed41c1a0f95026d83a040c4201110f708078434420e550780801c4149e0ee50e5081a14141a08a2851bc28dc04410a8381008088409860693054181834146f0b61002880f043c020521046886f24146d04c386928130a15070201011081a4c0c1a0807036b823440be2064501e08780439e20d65017a812a406c201e5009082a0c13920c67001480be20daf022105a8879440d7219f90310834543ec209c9036b8304a038f1c0100e38227e078219f9044f41a6e0d36057b0081c17c40c8a1e010e7880d8403ca010282bdc2d443ca219f9031087d840af60c12834dc2d84124203c10e9080c84153d02e7850880b9c0d36060101898258c11970b61006880f041cc20d2102908234411960cd1011a8388409820b510f10872a40c050963837d8233e0be206450f00873c406c20e4502608048414421be1046740c4e1a1e06fb0468825440be203c107308780411c21a6101b0822bc098201210df081e440c420373018983a840d021e2904b14343e16c200d101e08398406220521046883344046a04c1009082d4437c21f6104578180e06e609788457c280404120ed107d041a6e14020ad1034d822bc030f0b6101068248407821cf10e90813441a420735029082344030e1c0d0190813043ca203a103b0810c410261a0d06fc80cba115f06fb0468825440be2064501e0839843c021cf10e0082384176a1a8501b08391409820121045781d840c421f610d1082744102e0ea1040982834165d08af838083a0417420111018d865843c42068101bf82a0403c60e4100588720409220f010cc08710415c701d9057141a6e0d36013785d080c6c0d021a81054080a041c821aa100e0804dc12a205f10322839843c021cf10d4280d841c8a04c1045783882026f1e510130810c4026e08a0834dc0e841046017b037dc794404c219f900f780d5a02f705f103228780439e2036107228130402420a2103b08233a10470a0105b080834124203c10e788748409a20d21039a8148411a21c0d01908388409821e510f10810c410260823074280cba0287039504d981da43712014f01308050c03a6017a825bc0804044204b707fc86d24169203490ea4835240a92094900a4839240c9207f90d2480924389200550dfc82fe40df609f1058f837543f420b2100ca818041a02069b03018343c374a08a10587c249404950d0f868782c3c14f608208301c7004064203c10e9086ac43a220521046882484048e081a8587c2eac085e0b0f01238043c17410b0f8d5882a4407821e0105b0817c416a21e510218867e411420621065086d4435f20ea1016b82c3c11020603008d4343e1402098f045080dc419420d0f05d58006c085e031b05d08091c35620a9101e08780438021f7102f886dc43f520b510f288154402d20191024a8319408021ff107b882a1418120ea1016b82a043c52073a8687c204410420d0f0573810bc17421aa1034f81f84150206a105d887d4411021d310eb087b641ea1069b800882ea40aee0d2904c783904381201810eca82f841042) (ReplayFast.packedGroup 6 0x8e781288239a1b070a110669837840bc21cc10e528360c1ace0e2381ff803341c3f0c0107008772407821e010e908148411a2005106e4809ea1c3701cf06d34385e140207c9033382d5c0f0a1f4c813dc0884179600a30f28809ec13920d1504b48188405c20254813dc08843a6a1969031087d8404a90d6786b3808de0236023704c880a043d02027a8709c08041c1e0f4d06e1c21dc1b850e0f8278833941b490e0b834f82d4409e208d1055480f0413aa051700ac4366e0b920d9a813dc6e24085e01ce86b3c359c37120d290d848256c04f50e078130809320fc706a1064082a0405020e410d5086a040fc505d383808174c1d01027b83ac809ec19af074d051781c041d020469056981c4438c204810ee28063436220cd70780409ee04f60e0386fd831341bff092506f781e9a04f71b4d06d981c0408d20711056987184090201d10cf88222419120a81013d42b4e0e0206a1064082a0405020e410d508328c3502042f0569437ee04c20c3e83d3c28040402043105e9812e40ce61f790db8825443c0219d10e3c839841c0207a700008314404120f4502e240e6e1d020a4d078883c04042e039b0e40437de1eca08e103a2831e21317020105a882f2c0b420b4d05b08034400a2040701e0839843c0208f101a68380409e2015905548262a1be70a0104688254407820e610e0081b8416c21ae1020082b840c4201690cfc833821bdf022106f5c7a9436a209c9020386f2433f20de78f00819ca1bbf0de301e082344179600d101068398439e20cd10ea68377a1bc70f6504708377e0e8a09d086edc7ad41c990dd7838087e540fb20fd906a6815340082034101f08702434d2194d04a680534330202690798838e43c9a0e4c83d3c280408021c0101e087f440fd207a685e9c1fa43c4a03c10e9082d840952012500518794417a60b5086e9c11a40e21021783808085c1d0109ef8468827bc12a10aab855581142042f004900608085a175f0baf04c04373e07820dcb846882d421b8f09250db84370e0b0e00a486b3c088402f20d6706dfc172437120da68159c79440ce608d100928780407821d210700870043c4a04be86d3c1c041d020d29032f8369c0ba61a4c832fc197c0c990d6786b3836ee1be20d2906dd86e240cbe0d9b03264256e12b6042f0d5087a041502028103508060413220786832fc182c082e065e86ddc1c041d021b8906d3836ec0ba7047f05398193c0ba61c6100248030405650dbb86cd869320ba707010740811fc14e6064f0240836dc0e220a4d07888174a1b6f0ac1047f80a0404521a81032b436ce09121b39054080f841c821c81059c82dfa0ce7005102f8819ca1b270c4706c9825aa1b5f1b8904a7436ae0e0206a1059c82a0407c20e410d9c866041e220710868dc280404021c0106008346c08010da783058105c0c4608db06c54368e04f2000086b3c34a41acd0d9f857c83f121acf0d6706c7c1a441b1e0261012686e2412a6044d06cdc78641b2f06b900148103c188e0d938e7c80a4c3ca10d8f8130831321b170b810ec08198a1acf0d670309c1d640c260c4c86b3c35cc049a1b8906b34103e0d72040e86c1c02d43e6a0a6f0dc4834a41acf0a730327811fc0f0d0cd386698359c1a960d82866bc720419ae088886c3c0a4405261ab08005c028c0b420da100288002c16a50d83850080804095e08f9007c802d40e3e0c5f0071835fe36120d730f9c8187e0b42061e862fc1a4418bd061f86d08187a18bf0c5f013087ce20e3f0ba9038f835ee1be21b71051980a4c0fd104af8257835de361205f286b9c6e2408cf1ee9002f412be04020221005186c240d8f00510363818fc3c0204af023341f8e085e00628619c30cc140f0df10503414ae0402052b01104359e04021c8505e480f2403e20c850242822141a520d6703f1816fa1adf1c4d02e241f8e14020201047c80ad43e721b8903f1835ae016a0261002f41f8e01460b6101e08654404c20c3f00e987cd40fc602e7824083304394202e7045a4359e361208a284f5c3134021e044c8669c3f4401c502d7865081efe0342088086afc357c07fd0b178100808841ff21b4905a480d243a9205490f248392437821a4905248092438920b17062b81efc1fa202d7000fc08dc168e09f101308007a05af082103a88206a0f7f07bf041082dae02a20b6a83dfc6e24168e09f1079c809840f7e04f10e428321403a602d70e3041efe11e203c105b08028c01c71b09040d42c5e0bc21cc107a082ccc1ac20ba10410834a437120a770327829cc170608a1058782c5c09021c610e4287ba4394209a104f880f5c01c50b0f83b4827c403e203d7058742bfe02d21b7885b5c298410350c5783b48125e168e09f0834fc23c401e203c10f0082d840be20bca8189c21340625014f8f748053a0627031300264211e0e020e8103c686e34171a1f8d07c680e343b1a0721042342b9e078202f4868bc1c041d02078d0dc682e34071a1d8d06c68163418c20d168381c14c4131a0f7503ba874540aea0d0b0185835d40e06068081e3c6c64063203c7014840c4e331a098d018980dd212c70963011041f7e0a4207df04834160e00520582839dc1c04062e08bb00c6808aa0fbf07df01ff4342e0e020e81058a823d43a2a031502ba878341a15060387448252a12c709690fb08101a029f1b8901ca826cc0ed2014e85c5c0f043a4207e90d588772417150313839080b4a04470e8104088181c1e02022307a8415ee04420291073880d140af502e78650812840289057b8ea28272209af07450f4686e941942088104d08068413a204a4808fc2a4406c2029107388047c09ad0bd38110811941ca20bd28127c2d44049e1e5080a1c28041ee21fa90fa487a8205af09a1016b4135e04421d4504e48766409ae022100bc876641ba20c9084afc2804040208f9007c87de43e7108478440806fe0d420931054080104037e0b31019882aba00ef068102d886a04150200410140821e404720c810292822040342063881f7c2f8419bd023b81878255c0036)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f105a8812fc15c204950d7c87d840bfe02550d98820cc026a0e13029b86e2400020c7f0634800b4021201690dbc8194405360b15047a815d418c21f650314868a41502004103408694417bd029b83808359c0f9a1f150fe686f340fc60a7300d080a6c11010c7f850081c041d0205310052831fc015201910ce881c4c36f20d6702488385a1c9f020101108393c0a47069f01e0823443ca20b510cfc875141a2a00a50310836a40a45069f81008088438020c010370800041b5200a50ea283da416a2095102f8804941cc21e010e908073435c203610f1280cbc04aa04bf0d08817fa1c9f0a010cd48029401520e4f0653c0f0407b20b6104ea82b7c0c4219f90f2880acc024a0ca70e90878943ef219d10dbc81d941be50e4f850081c041d020221029881fa40a4208d10f2882d4419aa049504b487de436e2025500c88674436621b79024886e240e260d67070bc3f340f9a1f150de6878a418c20469053980684179a198104c5c35341e620aff81a0865320e270701074086c5411ea1d1501e6877343c5201a10389870a21a37020105a6836840b4200a3020382d8401a200510106826ec07820e610f00873c41b9a07350cec80d341c021c0d02ff80cbc00020699068d40cbe1b520b6901974346e335201590653809d415c20ce082ffc28040eca0fc48653c280402d20bd5065386de2174f1ba507cc817321b27022100bc800a40d720d930339878041d9a19cd007887b34152209cd01b081394014a0ba706d08028c16c200d101e08398411a2023502ff42e9e14020201011087944056608d104a880f041cc206e100e686b8415c20671043b80324373204f103b2816141f8a1b79012a839e43e920ba686ffc2804044206ff06ff805e4005206b903398794405661e010468825443d9a0a9101e083984014a06e10d7082b840ce20877006486ae438f20765049282e6c3e921b7886ffc28040402022106f7837fc16a208d104a88049407820e610e908700418020f65047081b8409521ae10f1281d14139204bf00c186ed415c21f4903b786de41a36000103b2836a4021106ff8110813341b4200a305b08034400a2020d04dd80f041cc21e010e7881fa432a207350468873e436aa0045051a833441d9a1bc90ea6870340dfe0745057f827241bde1bb506ef81dbc13160143063a813941c2d0aff801481ae4081e0dd905708050c15fe1ab8837fc10c4124a04b90fbc81b340dfe0dee8573c2b9c10ed0e5384618391c128e0637058b86c241ca60fd105b1829841b4205a10e9282ca4359a0859023d8188416c200d1002880f041cc21e01047886ac439f2034d070086f241c9e02968729c394c3a4a0b290d66821641782047b06a386d6410360de102f08729412b21b890327811fc14e60221034f833ae0a42036101e08780416c204a902f8833aa0d3f0221034f805e4005206b90f288234412a205f1062380f041cc21e01016683d9411c202f505b08776401e20a910052838cc0c4204d706d7c09540b0a087702784135e159a1f61020783764127204d68719c3a0432c205830780824e43d1a1ba505bf832841c65069f834f8272e0ed21ba507cc87e643d1a0dff025241a7e14020e81011081a7c15a209cb044f836bc11a2095102f880f041cc21e010d6482d843c221a6101fc803c40c42078703dfc658437c219f9078080954010207c905f482204159204f10e5082aa438ea04390488802421b5f0e810f2882d4408621ea50f4681294091601a10f148220403a219f10780800cc14a20a8103ff81a041b5d09cb874087b841e0209cb0f2882d4408621b510f468129403a207be84e5c3a04044208d101e0812a4139207870ce48345400420e0b044086ed41395069f811080b340fc20953034f822ce1cf20833012a87d84339208b305a8420ce022208ef0d42834541cc2095105a841a7e1402070107408227c03fe08d104a8817c407820e610f008700418020f6505b08275418a200f103108658433f20f010040829441102069f0497c728419421f110f4686604125e06510752820cc080101ff81108794416a219f904b4807fc04a90c4f825486f2407821e01046880144055f0a270f284227e044209c902038227c0951069f8d80808840a621c5904b482fa41ed2062b034f82d4409e20807072c8234412a20a75005281a040b6203c10730802a415020041060083d9411c21e1101f486a8402621ccd0f1883334185204d70157810bc14620a0d04c086cd418620c4f0115411ee07fe0c0107008772407821e010e908148411a2005106e48395a1ca70a0107a0833ec0fbf05b90782819e40e0a0eb90332815e40fbe04c100908394c079201f106428221407fe0c0101e087f44112203110ee082344006201db00b08724408f50e5381108323c0b0a0e528647c151c191e0cef01d982cac0b7608ab0738433ee1402022105b58191e1f8207c101828741417fe06470ee086d8407821e01025482a4406c202910738813043b320cfa8461c08843fca0fe503f280ae43972196502828708418420a790e9c8181437ca0be50ef282c941e820a6100a88230c1abe1fc4872bc74941782027a82a3c392c0a8d0e5384a18323c0b9201928727c1784398204cd05a68256436b21b89023f8193c14e6078706d1c080404421ba507cc87a34094a092f04e48119412721fc90278874a41b45092f8f5286ed402b204f10cd483d1400dd063780dc8200416d60420858bc1924162d09478500830941c850e478500802141c8d054782a380ecc128e012081d9c0ecc04410547810080884184e05bb0148839c43d3203df02a3800041392012107a6818dc125d0e4b8ff080e9c1c7601208723c7c1416d603248721c2804084a0e3f85b5834920767063b07b4825a407660e70831dc18ec044101838dda87a9403050e3b87aa810640e5e075a871bc6c041d020ff50528838dc1c4f0e8100408389a1c6f08cd0072438ce010208808717c7f440dd20cf501e08780439e20b61025480d841c570645013d4389e1fea0f3085b5c3d0416d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d90f8c801441b9206b30e60803343c5a06330413c3f04345a030500648042408621d088319c118c03b701db070f41ace0d66063304138118c162701db033b4209e140201d507e081f041a721a2d0f6a86b5415aa03050e82838b40c5a1b250cac81da4371208c105318043c00be07b503488209c19c50633831981c4e03aa1ad5056a81564364a195906c881c4a0c67046303c3c076c36120e1e80edc23541cca072500ed8019433aa07690dc48043a0d671b0903598303c191608d50faa839940e4a01db07aa801940ed21b89011d4303e14020fc1069c80c14181d06b3850081d4c0dbf06df018c868641b42052b017c82e640d6607c101cc4322e01460c8a8727c28041c9e07870319816e41e0a06790382869e411aa1f55073283ae40cca0579073382c4c17f70d9107aa42c4e0442075303778330406321ab10e6482a441192006501e0839843c021cf10fd28300411c202110dc2812a43c221a610628870440dd21f710504817c405e209c9020c804841fa20b130392837c40b260bfa8589c1da4175600bf028182c4a1ccf08c10cea418ce0c6605470d848399c0d8d054786c8815620b7705bb0123418ce0f6608c10cac86c241cc703a7073182b6c0c6507b38d84824fa0f0f078703d982804361203a7049f83f04345a0e2d03168151c075f0121020c80884075e078b04e4424fe0cee093f061d8361a0f670a0102dc83c140e0a08d50faa839941d721a6502bc81ecc0e4a07690d84839bc0e7e075306608392c00ca0fd10fd282eac0c160503005f81a8415020e41066f41cfe0e7e02910738836a40a55073f811086ac43992073f01e08398409521a8504e48044408320de9050f439be044201790319819be33aa066f07e88243a0cdf066f0e648398434c2058b003287e941756060b028180c6a0f67022106f880e9c0f66017903198320e0aa60029035c86ac4399203c1073081b84039a1ae101cbc3f14072d0633839781d4a0f6707b302a986ac439920a9101e0839843c0204e1060080f6411c20d65010881b84370a04a904ea8145c3c221a6106288704435c21a85037487dc414121b6102f881eda121f0221048780a440c660a9102608780432d20c828735c0b4c00990e6786398398e1b4205a102a382a4e014603bf00054151e140201d507e081f041a721a2d0d6a82b54060a1d05059f416ee119205bb0e7880ecc05e2012083c3c28043612090703c38091c07421ab10e6482a4407820e610f0081384180203d9047083594042206e105b086e14095209d50f088698418a21c110d7086a143bb206e90fb88282436c205f102a382a4c17be01d507e081f041a721a2d0d6a82b54060a1d050716818b4167e0e5b83c5804840b7603b28549c28040b720f050d3c823543eaa0e6502c981edc08220a9301e3c250c0d72096b01e383f4400ca1ba10fd28236c1cb50a93811082a4c13910547850081c2c08220d5b033c81c1411aa1f550732815e41eaa072503b486e243dd20e5f02a383f4418050e5f84a181ae412d603c707e88019437420e5b830582e021ab700a3063941c2e1402020107e0834e4345a030503858032402121da10660810c40f8a0d5b0f3c42cfe1fa2082683c5c00a40d72078a83c3c28040f0e046306b3c1b1c1e0a1a79046a8399433aa0f55070b86e2417b60fa50218824943d0a0ae78ca88314407820e610e648152a0d8f020101108321c0d8e00a283c3c280403aa0fc103e0834e4345a1ed50d6a82b54060a1d050716818b432b20559053186e24104e077f85ed8174c05aa0769021887944364a0951049281dfa1c9f0a01038083a041bc205e10e60872941c9e014b80ea83f04345a1ad5056a865640ab20a630dc4836dc17b6047f05398174c05aa06bf047481da40d22010b0d9281a04150200b1023481c44009200c102188249433020f01067080e0416220f3100a586b821c9f046307278385c36120bdf014d8387c0442078700bc82b9c01460b6101e0823441ace0d5f83b486e940b860a2d0f52810c409710ae7811082b9c11a2095102f880f041cc21e01037082d8413aa1ae10d4280d841abe092b86d480294368a1d4507b482b8404aa0e0b0495804421abf02010740800040a2e0699056f8188432c20d5f0f52805640f221b8901898359c11d21a8d03b480934189a022d063080c2c08fe0f01034087584167d0d5f82e18359e06260d670455c08b40f9a1f150dc4833be3dd2026104a542b9e3ca20b510218812543d4a05c3018982b9a0f0f0221049b8272409521bc901e08780411a2005105e58028c092a1e51044f80c4c08621b5102e182b9e1ace0483811687f34379a1ee901308120a126f0029035c80294126e0e19027881b4c3ca20ae7046841b4e099a00a303698103a126f0a01010080004030a04f1049c8135c07820dcd039a823443ca205a100518083439e21c0d0570824da09af0a01037082d8415c200a30f28825441cc203090d708032435720b710e844385e11aa0e650392867541eaa0713853181da4371205d28727c28040e020e8106f88393c0d3f0f050d3c823541cca19d507aa8298c371205d306db82f6c08fe0a73047483e94021606810540811a40e2200490060810c4124a1981078087a1407020b1106288308c02970e6100c880a143ef10e4f871782f7c1c9d029b8478803c405360cf08353c1c041d021b15047a87454062a07e103538052c1b690e4f86ff8364c1a360b670727831fe18fe069e85efc6ac4152208c9014dc0f043c021cf105b0812a40be202f1013d41a7e04420dc3034f870b41b9d0dc38100808841392009906e4839843a421a710ee48370a18ff0201011081a64030a0c2d04e4812a4379203c10f0081fa4356206730fbc814de19aa00a48727c201c1c9d0b678500810c417a6092504c7879443ef208d104a88674407820e610dbc83d9418a2020905b34393e0e020201074080884174e0e4f04e48227c095200990de4837241cf203c10730878043a4207e90216823c41b9a0735029082344146a1a710080820b43b92) (ReplayFast.packedGroup 6 0x5ef85e9824940f4e024b036687de218f70701063d82e240092070902f78163c19450c7b838083a0433020c7b0230839d40e6e04588353c1c041d0205310d8a823d4062a05750e8a8216418c207e10353839640d0205b105408010435420c290217810a4122a070283abc1d5c10ce01d5007a87dd411aa06490d86839ac1be202d68433c219c14221b0903354236e11d208da8485c2804040219d10f8487de43532090a809fc1da43dd2013f05cf8296c0236012f01f88778417e203e1000d80fba14b70957005f81a8412620a8100208390401621a410fc08296c3a5a0d2d011387c44013d022783808660408c21c4107988089c3a02059f00b7805040a5a05ea8335c28040cd60fc103e0834e4345a1ed5045c802e4378208010d6a82b54060a1d050716818b40f6a0b3f03c58179c364a091b0f2883194086202d50dd28328406e208db003b808ec0c9605590d5882f3c078205ae8335c19ac037206330033419ae1402066b051583094180a0005045a812dc0c3e05e70f9c419ae140202010042804e4021a0d05040283bd40dea066b025b809641fa20da100518096c16c208c101e08256c3fa207e90dd286de41b8e1cf48515c28ac0bb60e650124815fa0bb705db037187d540afd06e382bf801940e4a05e783b487ba40bcd013f80e9802ec017e013f0371415fe040204b7031fc36840b4200a305b0801440c7e03c10f00815fc35620e01020380a443352058682edc79243492060104f881da43dd2010f05d08178c11450a2b810080884145603490f2486924049204b707e881684014605db05b080e8407820ba10268865441182095b0dd2822840862081e8515c280404020a2b016b87d541cca0eb903328019411b6010f0cea818bc04760f55030b80e9c35621cc9054880f041cc21e0102708300407b208e106b2808440dc21b850254827543c221a6106288704435c21a85037487dc414121b6103db86de41bd206c905df86dc40e5e0001078c82eca14571ba507cc80b5c14020f05033c869e41d72066507d2819541456079b01e087f440fd219510d5886de410620e710249811941326052b060541e6e180208e103cd4219e1c8e0947031b8219c0ed21ba507cc8053c03f60c3b034187e643a4a02d7840d811ae014605db05b0801440c7e03c10f0086ac41c021bc9023541a0e1402022105b5807de14c20f05033c869e40e4a0fa5032a807dc08ca018304e4812a401320dc901e0839843a4219510668877240b250c3b80a8837c43f31014f85e080544023d08678d848047c10ce1a4901248053c1875086785738219c1cca0b6b0d6642b9e3eaa0b6b05944219e10ce0c3a808fc6f0417820b63008f82ffa18770c3b00fdc792416d60820861dc30ec0e4a0b6b0fcc430ee14020c3b0782869e43a4a006505308241c03f60ae707d28328406e2091b0f28831940d72007703418091c35621cc9054882f3c07820e610f0081384180203d9047083594042206e10dc2812a413aa1e110d308704435c21a85037487dc414121b6103db41a0e33aa07e10341810bc35421e81054080a040d420c090f4a8265c05ae06388341c0c2c3a020f550e58814bc35620bcf01e081a0a123708d1048d817c218770b6b01668206c082f0fd100518176c082e060b05b08014407821e010d588380400160c3b03298197a190f0b5b040d4053e08e2086701008088406921d490f2486f04389200550dfc82fe4029d086785008219c04670fc103e082f0416c60071008fc770436c201e501e08780439e21b85025481914023e0b508433c7ba410ce02330e9280b34190e0fd10105408ce14020b6b053083c1434f219d50032807ec0fc20fa50650808cc3ac2026b0111809fc1f020273019d4219e0c5e086707e882984041602cc8433c2804190e02470782869e410ce00e68317c23440be203c10f0082a440522062f073841d5e04421fe507f281f9405721cb902828708418420a790e9c8181437ca02450cf286c24097208d104a8817c4024a03c10730878043a421c01060082384176a0c51054887894103e0291073882794374a0ca103ab82c94170e0a050f74808cc134201a103f341d5e040208db00878006c061e1ae503ab87b921ca702210729828441c961fe507f281f9405721cb90cb28141438420c21053c874e40c0a1be505f287794101609c303b486c241ac6047307e886e243dd209e30f7282a2c0ee71ae5012382a443c0205f1025c4278e13c604b884e1c281403e20df104e1812e41fa208d102f882eec07821e010e008300411c20a91028586e240ee603d3012387b9435ca0d9102e941dce04020f990e028280c0ee600008405c37840bc21cc10f7286b9414c61b8902e9829cc1b6e0a7705ed81da40d7e09e5050281a4409720951073086b8408d2071104928202a1c970a0101008392c19be0d7b023382c5c3e0a010d040283bd40dea0cd301ddc37840bc21cc10e5286bd414b20a630dc48174c17b603bb0e7a807c41be20bd3071786de41b8d0b17850082c5c1c9e042500028287c1b0504678cdc826e41c9d0d7b807a87dd41c9d0cd385008080419a601390086820141dea06f5047d81da436120d7b0e42822143712081b07e88119c1bf70dfb0d7a4119e04c201d30233802fc14b2071b066082bd21af71b890335c206c1fa200a305b08014407821e010d5886f241bf6066b0d7a423ee04b201f106f8828cc17be0e2f06d081684014608fb002886de43c021b8906bd86f240cd60925012d86bd417b61cf48669c2c5c1c9e0cd3050fc1da4374a1f3900a2807c41be20bd304af4337e1a0a0c0507274392e04020221005087c84037208010d86810143ff20e4b0737c24b439820e6e8725c1acc1cdf1b0906c3c0be40c671ab101e082d840146081a8359c37840bc20d0d0dc48298c08fe0a7305ed836dc0ba606bf0e8681da40d221f2500f88029415221e010218819ca1c9f0a01058b8393c390a03c900f883214110a03ff0600808141c021dc901e0839843c021d210448804b406221f91039a86ac40a42)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175042980ccc12ee0ae90736819b40db600008677c2c840d120bdf014d8387c08c608a3073581c040a620811067781d6436b207cd062687ba406ee04690744832bc19560a8d0efc803a41502074d0da68328c199e0053803b808c4154205b103a18014c00821a4d0384806343c620b310d4a82b1c3a610377823483a2400b70ad7002d80ddc3bf200e903a68134c369a0077054081d0c0d021a4d06c586e0219df0e81067781afe0bca1ee90114828a4085e1f9901168093411fe1aa10d28829dc14e60a81002081afc0d021c290d148107c11a600c1002483c0400460a5101c0838a4375a0e58820fc1c041d020a4d078880b6c3302002704d88107c34da0e588677c33bc359a1f9904ac82804087e049107448252e12960c7b8efc803a4094a1e8d003b810c409e21e5104688191407821cf10e00823841c8a0401007b829b406fd043f874482afe0e020e810298800ac14e6094b0340866043bf20a81013680e0438a21d6906b4806d418460269055f871a438da0c6d075a433be19de043f0f8a831ec018200490744814fe0a7e073701c486b64042d0737810083a04358202db004083a543dc20c4f009f871640e6e1df9007482cb4065a1bb5027881d0c1e8a064d000080c6c35520681054082b0a0e6f070100258660438a201a70027431ee0e020cc305c483a0404261ad9063d87d0405b609b107448297a18f70489056082a0405020e410d5086a041d1200628109c1e2419761ec1027480d04196e1d41064b4330e0e020cc303c4812243d82053f054080d0409d20e410ea08169c1a810cc3838083a0435b203890cc08390403020a81014081eb4088204890e14813fc08da003f06b8826c40852058104298330c1b5a00e9019a410fe1d020531023482aec136a00950436801b4087e0cb3855f832cc1502048906a742aee0e02020103918012419ee01910e2882a2410a61981010b8009c15d20e410f708000415020c4f0340804fc3f1219a9034c872c419971a9901ec8676407820e6102908234401a2027a8391c1c0411ae0723024487b0409d20a8101a0820ec19960e410ea080c2c157605408677c08b4049a04690677810fe1d120cba8677c6c0419de043f01c0837dc1c6f0a810720802c4354206290e40804c41c6e08d7039182b043f5a02810d4087e240f8e058104c0438de36020e810298803041e021ee10627804fc38b20a31052187e240b621a81002080a043c620ac10d60838dc13020fad01094290e0b021bad0521437de0d020cce821fc10fc0e010cef8380827ac087f19810744829ca13d70e8101c0827ac0f121ac106a880b6c3dc2008105288313c027e043f054081a040f5a0cee821fc308c087e0191038a86eb40f321f89003b87a940b620b51002082344399a03c105d6828341bed09eb8fea82b04008202810e6686a0419df03ad02c087e22039f03c1073082d8409521d9104a8809ea00ef1bb5013c824dc1b850cf7838083a0401361981078880e040e560a81005887204061604e9067b836dc1c4e078906a883c0206170d410ea080d043d82030b0d6041cae0d0204410015813a41a81013f809f8088201370e41053982a0409d2009a8185c1c041d02078906a8801241e021981004080e04071508a3838086c040b5a19ad04d6876b43d5a02ad002c81ab4395a1ee906d6811043a820a8101a0835a43d820982818bc2124062d09838740811a411ae0a1504c1835441d2a02da8555c730416420689063941e9e3d4a01588479c23cc1d0101a785408069a174703eb05d1425ee361206d28729c1c04360203950729816b417ea19ad04d6806b433ea016500a481b543e1a1d65008287ab412f60b6b002c425ee1422097b075687e84361206d3071781e9c155602ad045180c2c04171cc1054940c2e0d5a06c702f0872b437121ee9034a8070405021a8101854228e114605ef82f0872b43dd20695022087504150203410e4087b0402360d4e809fc24dc13910aab84f980b5c0bc20dff0d56878a40342067b04ca82aac0235067b8f148166c034206a1033d8265212f71fa504bd427ce032a1ca504f941b4e35220e1f01ff425ee361207a704bd81ab43982081b0005c028c16c2005101e08780435620e0101ff8002a12f70cb104bd41e9e0ed21ba507cc80ab4155a1aad00f880b5c17a70bd30492872943ef207a706f781b34127206d30125425ee12f606eb05568220c352204f502bf81f84118205e10401872b211070e2f070f80ffc0d8e05e10e52872b40d4e02ad0f748220c062d06a786ff82d9c0eaf0d93068d41bae1942037101e281bac0901097b87e88046c11461c8106f08178415021cad034081f8412f50e538729837540aaa1fa100ca86a440baa04f503ab837840bc21cc107a0832b40d4e013e8471c3a043e2204ad022c874c43ac208e2809fc04fc17b70601016682bd400ca19e50f54822b4340208b503da869340c9a0a6302e982f6c1b6e047f053981afc0ed200ad03488163c0899013f809f8749408420325041082ca4359a0d2505e086d6412b2062b059281f8414e60a4b072c81a040b621a8105408010405021aa10d20804c4399a0ccd0614838340382042f0d84817bc3f3207690105814c40e56094a82f7c3a040a6205ef02c787a3419420371003b874c43e5a0f2d0396417be374a0f990f46817bc0949013f82a7804fc0f9a1f1500e781da419dd013f809f8073e361201ce82a7c3a040a6206c50d6282b140a9e1b2880e7c073c189a024d011681f841b6e07e3023f829cc18c20469046d827ac14c60e590d46831ea039f0e8102988073c0fca1b2d07e682014000a0e65012482b543ff207cd0f8a81f8418c20e5902d8801040472073704cb87f340b1f0925021882f4c04961e510fbc827bc0d9a07a6839bc6e941f321fcd02f786f32039f08db065f8386c039e1a8d0dd283e640e6d0c7b834081c4415020c7a839bc1cdc18c2058e839bc6e040d021a81054080a041c821c8106408163c08d20c7b03884163e3dca0b2d019686bd43e6a0d0d02ac835841eaa) (ReplayFast.packedGroup 6 0x221047982724097e19a900528242c0802049106fc81d943ef2019104c5837ce07820b6104ea82b7c1be602ae84c5c1c0411a20b51024a83a2414e60c610f14866040482098b05754242e3cd2090b0fbc837b419aa0de6825bc1fa43ee21e2501e0878043a420b61025480d84096d08f38e0080f040a420a4a84cfc08043e8a099e8525c7004064203c10e90823441242027a825bc049404f50a97808082a5a0eaf0689037fc1bfc0ead0d5786ea82c840baa04f506ab80dd41052196d025b832b405ad04b7850080804096e058f06f081784398205ed0336879b402da03710630836dc14ee0a7303f08292c1cb2068105408690419b208f30736819ac11a2095103228049407820e610e788748438020c0107b2823840dc21ae10eec833d43c4a07450207812fc02860def0dbc81d94065e076f0000423ce0e020e810f1481db411e60dd300248030433020f010fca82baa11e70e81047983c0433da0a6a8677c6c2419de1cc105498206a19df0cef00f482b9c132f096d015682c840d120bd701308016215cf0ae7050882a6c15fe0997011782f7c05360e1f02f287ba41452042f06f081784054a004d01268313435421a510540801040d0200350407811a40f320c61072c8009c0e2a0241079842a6e0d12074684cbc2bfc045e0de102f08265c1c0d0aff859081d1a132f022f023182f7c05360e1f04cb81d1e04c202a484cbc265c04c2004d011681d1c1899026f81888073c34c1074783a3809bc175f080f03cc81c540aca00268137c3184141f1f890340816c435020a81002080a041c821aa10314872043f020c29056083e541bee1b01050781c0436020e810408811a43eda071500728660400920dd301378294402e20c9f0df8437de101e079883a3c08043602074703f0836040b02044d06fb82b5e05521fad027882b5c15520bae846fc76040702002686fbc134c15020df68713c3a041022006b07138237c3fe10e2786a18389c15fe0d4c83a3c11a4101e0799043781d1c1d120a768437c1c0409121fd50560836dc15020041014087eb40ada08490720875a41ad201310269878c43502044d01348159c18621f8902a880e04083e012e83a3c1c041d02053103a3821bc0c621fad000a827b414e6002b0340816c403da0a81002080d0401621d6906b4804c43c620fd50f76809a40ace0a310618834ec1b17055102268107c145a1c710cc08362c07021e510798831941dda0a9a8437c3a0410de1b690024803041e02008906eb421be1d020711043782a0419b21d6906b4804c41a8602690780826c40ace0e89045d404be33021c7105164159e0a6200a90e188029414620c690f628393218971b0107408008413620609062587fc20e8f00d30540821be0d020ab28069c6c04354200d302694203e04020221003b813c40cd608d104a880f041cc21c01027083d9411c20b610254827541bca03f9009f805e43d4a080f0500808040002051704378056415be04010566818840e8e19f90376810e20cd71e5105a8867e40d72066a84cbc1c0409d21aed0d4682a3404c2004d0116831341b6e0d33053b829cc0056068102d886a0415020041014082bb4354202ed0d20821e419b206290eb4835a402621f810e66878c416620c290e768265c3302038107888159c14b70d8b0f2882d44086219f9035c828b40eda07990335c7a9436a2040682b3c1c041d22056703f082904142505678d8083a043eda07150538803943eca0b6d04c08159c15970c310676809bc09da00c105658306a04df0e8103888031414a2026e82b3c14c438620d7505184265e0e021b01074082e241b02004904cb8159c1857076d0476828b418560dd302b287db4193e09810780830c414a21c3102cb430ae0aa21b010740814c41ba60f6d020f815943eda0171022681cec366a09b106154159e04020e8103cc803b40ace0867823487db435521d8106e980394000200770528813c41e020aa904d8874c40899099784cb81c0e0aa2070305b6871c409a507038d80814c40eda0a2d013483db4083e04690eda805c4089a073b0d9a87b6414620aa706ed4265e0f020567039bc1db400f20dd307408327c05b60081074a86db20acf0b6d065c8290418c2056686c5c1c043302065101c083c4411a609a1061142b9e0e020ae705b587e6436b20225042c86b343dd20b210344808bc17be029b070f837840bc2095906c581cdc158704e90d4682a3406da1d6d0539800ac3302068102d880e04150200410314875a41ad201310f188282c0a6205810618802a4386200a50134828c418d2026d0726835b401c90737838083a2411d70a73001582b5c330206810d408194407020a810140875a41ad201c10d80809a438a2026d061181a54134208d30f2882d44086204950f4683934031208ea8469c280411a2064501e0873c438020e45017b4107e039207f10218807ca1927070102208070415020281072086a041926198086c5c12441b020c7b06c5438ae1a420e4501e0873c416c204a907154362e0e021b010740814c41b1619c107c0806340ca60a8907f88129400ee04f1053a83a240c1f0b81053b81a040b620f010540801043dc21aa10098878c4189e09810618804fc3862060e8329c14c40d2a0441042080704005e0a81002080a043dc21aa10098878c435020c4f0329804fc3f5a056d0e2c8134c18b60c3086c5c3a2414ad04d38d8086a84336209810ce2876040d610a57810086c041702068102d886a0415020041014086a843f021e3100e08295c15120ff100d882604094a07810574801dc394200010278829d4186200a90052866a4027e0937044f812a40b1203c106908293a14af1b01034a82a8406a209810f4686aa43b02006f050583d1414ad0c7b863d8280219df0cef0563c08bc199f04f502bf433be1bc205e107a08729419de06db81ba820a432da096d011280a9402da1e6d0f7481b6c00920469010941b6e19ee0377036d83754157d06db814d8387c0db50377827482afa0db7070102d3808041c820a730540821240882)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b04a7839640ffe024100134213e15d603c101ec86b243b4a09d505058213c0d2f07a70d5481a64159204e50e6a8056415a20495034b817943f5a056d02748306c0d021a81054080a041c821c810560800ea183707010d80814c41836083f0e5880e0411be1e7504d081f6419b20fd902a682a04008203e10e148702434a21a69041a80534330209810134828c400921c310726820741b69083f8d8083a043f120d8102c08009c130200d30d2887a0415020041014081eb403520c09024487d44006a0fd90f4a82644075a0f3105e683bb4107e0078860dc06440e2a1a990013872c43f110697853b829cc1b6e003b00158253c00ea001d0474808a435421a510f4082a040082028103d6806a418121f5107ec87a540d2e0191038a86a64004e1cb1072c41a5e1d02069705e68268400f21e750e58839641b02002701d683bb4107f0e27041f400ee0e021b010740814c40d0205b105408010401621aa10098878c404720c290217826041462058107d6870c418620551020f80b540eda1c710cc080e040e2a0f31077683c0401820c4b038842bae044207e90690823c435621d11029082344014a025505a88794401520cd50d9880444092a1c2d0f52831940862014302788735405aa0191053a86fa40eda1a0904d082bac0d2e068102d882a0400820cd9001d8306a0d2f002b04a7801d40d2e1a508575c7fb43f5a0697060d4213e074a08450ed2827540f4e1cd5050586aa40d320159024a83a243602053105398213c1a7700a9005287324152208c90cd2839843c021cf10e9086a14141202f104d28095409e201110df486824088a066700c181a0415021aa100988316e18b609808427c1c0404021b0104278199c1b4a1cb10172826840306068102d8807b415ee0a81002080d040c621a8d003a8005435421e310f76826040b020d3b0611c30c40f6a0551020f80b5438e21981038a8308a0307094f00c18694413bf0041001a42bde0e021b01029881a040b620a81002086a8419b201310f18810bc13020a3102c083eb41862055100a180a143ee20e610f0086b8406c20ce1012a8319408621b31060d80b5435da1c71057b4213e0e021b010222831843c52084f0f28810c405aa076d04ef81a040b620a81002086a8419b21e3102178260415d60581026482bcc186109df84a78396434a20027002083f6415d5084f84a8817c40c8a0e610f00873c4350a00f101b08391409e2025504278293a1417019b04e98000a0f4f1bb503d342fbe0442002d0cd48751416a208d104a880f041cc200030d7082fba03071cb10d5a87d341cb20f4d06d28009c134207150798433be140202010110814c419de0f05033c81c1434f219b904dc8059411aa1f5507328199434ca0f25059081a24149e0d210522828241c8a03c107308780439e203a5060080f643b4a04a90d42803c415220361032280ffc36120b510f28815ec18ca0de102f0873041e821ca507aa867543a4a06b904e487164030609690e16875140caa025506d2813c4014a1b31008886ad414ea00a906d482b441d120c610f1480004353201910505821d4085e1aa1051282a0407c204350d128277a14170a0b0015816040d0208bb05408012400650cef85008080419de0fed009c81fb433ea00f50682820140dea0975055c8391c1642068905088038c1bc205e10e6086bd414b20d570e42807c419b6025886abc6c2417be026f025b808841aae076f0673c148406c203c10f0082d84095205f103398339c16a1076f8110811a40ede066b85b08034400a203c107308780411a20bd10de482d443ca2066b035c80694139201430ea2814da0edf022103b782bd40fc20849053b808ac0e77073b03458272411de04a9012a80f0412c60dca8345c00a40d7200a50339819c43c021ecc839dc39e433f2089f0339800a43c0200a50f66819c204571b010740808840a621c5900bc829ac1cf219610cfc807fc1e0208d104a880f041cc206e10d7082b8418c20e75072c81a040b620a81002086a8402620a470f1886fb41852042f0518876d4366a1c31011581cec0d160f288535c1884106619c9012a41dbe1d02098b031087b840bfe05510492873d41b3619c9068a82d4411a203c102708359417da1d5501f6816241d12050d00d2829dc1b6e076d0fd483c0437ea00c107d081c4414ea0609001087fc418120239054080104354205b104a74366e04420d9b04e48026437920e610f00869c40ce60671029b417fe04421f790db88107c065e027b04688254407820e61027083d940dc201cd0d70806940e8a0ae102ff8162403060ce1008480d141391032f82548026407820e61046882f440cd601a484c5c2c2437c21c7486abc09643dd20cdb8130811a4148707230024810fa19df0a010100833bc17ea08f9007c80ad43eea0c05000281ce41c860b21034486c24096e01430f9c8214c390a088501308290a10e703610f00828240be20e2105108794416a21ded0d7c821ca1487081b044dc092c11360de102f087304028a1f35005a825dc08d20441039182a0400920a4306494214e045e0de102f0873043e6a00b50f748098408d207230024833dc06ee085305448336c0b0208b506498107c12ee014480a1c07c43ef10cef84bd833bc1be209f300a18355c1316096c80a1c2dac081f022504c5c1a2416420afb854b8387c096e02af8f0080d8408c71bc9052582dca1aaf0a010100828441aae022f05ef80a6c1c5e0e1f06f08178439820463025b81d5c055e0c378fa2830dc1bfe0b690db887de433a201a5027082f4407820e6102908234401a20099013d430de152e1e010f6680d843792099f05258129a055f0201000086aa4055e077b854b8780406c21bc9052581dea055f0e8101ba865b43cda016d0234837fc0d4e0e6d06c9819b40eda0c7f0278829d4055e04a90de48313c07821e010f70804040ce604bf063283a241b6e0a77063083c04018207110010830dc36f206510f348009c3ef20e5902a882bec0b610c378500812441bf20c3704c540abe1402) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbb0694815dc135e0b510f2882efc3a4a018104b480a043d02042f012b839c40522057b01a2812a40c7603c102b1814aa04af1ab1054880f043c020c010db08095a01670f410e928163e1a520d3e843bc0804072a0b210275837840bc21cc107a083d5433aa1d25069f82ea43642052903cb81c941c820181054080a0417d606810f408348414120e45021780f043c021cf1060080bd401e20a910d2a8267c00020c338d548009c156504eb8344813aa16f71f2905bd8113a09d704eb0d044223e1c02088f01fd40e6e3e821ac1006080e6a1aa71f2905bd82a5c3c020e01058e87b3437920d530619821dc073d09bb8f9480dae1242036b04dd430ce0402022106a980294368a018506dc41d4e19820752843bc6ed410ed0d3f8d80814c41ca61c8d018e874741a3a1ef506fa8147401aa07f906ac82634123a1a05008e8294c14220d3f030e830cc361206d302c781da401660dd50fd0813d43c3a1ee9005d80c6c01b21cc102bf430ce0d2206d30619434fe1642068905eb430ce072a026102c7c287413e600b306ea87e8409ea1e1d016b837840bc21cc1065687d6401b2058f063081f841c3a0e590dd28328400350a5385b582d62016700b307e881a2401460da102d0829840c3a0b61002882d6407821e010fe886ac41c0203ff052981a4404c20c328529c6c2418660769052982d4e16a606c68529c178414a61f588619c287413e60c330663c1784398206fe8059c2f5c0c3a00b30d8481b4c1a8e0e2f0519803641bc205e107a0872943eb20b590dc48331c0d4e0dff05d38087408d20a530213c046c08a20427002081c541e2a1c688663c28740ed21ee9005d86e04070204690663402ce0d2206d306a382f7c1c5e04b7014d828cc1bc205e107a0872943eb20b590dc4833bc0d760a010100808840d4e0dff05d3808741b260c7f0234813c401660075069f82c0e16060bb90db88050c3e8a09d30ce880cbc034a09c90270875141b9d06bb8d0e8073c1bc90d3f85688318403421f650583818a434520a81002081a8408a20d3e8059c3184061e00b30fb242f5e072a1b0903698351c17be0e1f025b80a6c17ae022f05ac817843eb206bb0157833be04c20a1c835dc1aec055f02af054b41aee143a1ee90407811a4043a1df9035d4394e040202210729833bc01421f21064681234011a1f0d00dc82004361a1c1d0480818dc16420689050886c241cde039f80f882a5c073e00a48737c7c9408e201e90f74839bc3bf200e9060e8743436120ab70496873041b0d0ab78658810c43ca208d104a88191407820e610e7882d8418a201cd0d70833d41c8a0b730d5c80324156e088500308367c1ade1a088737c09841cde1b09040d817840c060d0c85b9c029415221e0102f88289e16a21e510da88289a19df02010110833bc36920b4901a4875241a92094900a487924378206490d248292404921c490680807ec16420689050882d3c13e208af05b982e84398200e285b9c2dcc118206fb06b0422be394a085e837dc7ba40df604e90d4682a343bf200e9053b800ac1d4208a10340816c4150200410d2082cc40f26024f0468825440c8a03c10730873c4380208e10d3083914115e0ab68127c6c24049d08af807b822bc0c0207e1069b41e4e14020b6100688248407820e610e908348432a20cd1019081e4a0df71b09040d81bec16c200d1049080f041cc21d2106908234419a203210f28867e4124e0ea102ab80dbc09220261021f41bee0df608d104a8817c40c8a03c107308780439e21c0104708314401e20e450383878b406ae0a0d0125810c410ae00610300803dc10920b2f075040d5e04c20357026bc7b840c4219f9026b42dce0bc200e2869bc31841a6d0d6f850086fd43e92058906c4818841bf20d6e8493c11a40ffd0d5381008354c044106ab83558249a19df022106778309e3fca0fe503f280ae439720505053c874e4020a06050df28779407720b21034486ee411a205f1009280f043c021d210e008300411c202f505488789407fe0b0b0239837840bc21cc10f7286b94184e1b0905b9828143dd20261023481ffc0e461c0500248212c03220cf68613c01cc0ce209d38d848274a19df0a010677807541f821a2d0f6a822e4017206d50d6a82b54060a1d050716818b40a020b2103448213c1cc70bc107a08054417fe1dc10db080f043c020c01025482a4407fe086a8427c28443612084f0cac8730412860e6302ddc16ec04420bc901e480ffc0c360003061380f040c7608d105334398e1cc606af835780ffa109f022106588213c129f0bc901e4807c407fe00030d9287724078208c10e908148411a20dc905a887944129e055902f081abc32d204c084a7c08840d7209c90f52811a40ffe1cd48427c213c02d706b900148794402d600c88427c0884109e09c902548026437920dc901e0839843c021d210fe8813441a4208f1039a86ac43a220521046886d5433b20cd10d38808d4386a1dc905a88794418ca0431016a81d1407a60de102f0872940ab2020104bc82e940766063b0d5a809541d12011105688253c014a0da90000809e4353204f1020e86fa4149d094f8100821dc005a06710278804241f520a7502a887a841342094f0340816c41502004103208690410f202390520818e41a3e1a8d0d1c4253e0056094f047486a843d020a810140830243d2a06f281d9c080406aa001902788293c14421ea103428362415521c79000040f4e040203d307388048412f20671043b83ea40abe03b28427c71640d1e05590762811a403d2084f0e6a87a9416a208d102f880f043c0204a90548821ac00761b250f74809841485068f82f0810640d1d084f8ff0811a40ffe1b250427800ec07bd07ff8f74809841fe207230024833da0077047105f78213e0402022102348213c0f22096905f481f2416a208d104a8817c40c8a0e89063080f041cc21e010e78829dc14e60db701d280f64108a0a0b06f286b8401e20e450d5a86aa43e8a04f105a586a6439aa04450f148288417aa0ce1021882ee415a2) (ReplayFast.packedGroup 6 0x5f5058080c0432ea089d0f8e81a34147e05b70223834a43dd20acf0667837841cb20681009581a1a0b6f009d07a0816da147f08e902238188e16d6009c8609c34fc017f0ba902ef4367e10b20f4106cf42e7e16d6035881b5c7ca406d603ca837dc1c043dd200da82bdc66e43c92057a86b7c6c04072a0d6f03ce834fa1adf1b010298810cc1a7e1b9d07fc82e743d3a039d001c807d43bea1e650eac81c343b3a0d9d02ce835bc0bc21cc107a0872941eb2065901ac86e240df61fa1024e82e7c18c200bf06098188a0df70433037d828fc05ad06fb840880044086600e38f808046c39020a8103d6830240b6a199d0cda87b241d921ee9064e837c41c5e072d035380b4e133a05250d1c867c407590d6f8d848342e199e09d282dbc1d44199d056f80ea83b543baa1d5902b78213a139f056306678361a0ea719b902bd4158e140205630f82817d4064a075305908273a0ea70ac704e7c163c15710ac781ca808ba0ac7020102b180e5416420d9f042782b1c12bf04b504af81fa43ee203c10f0080bd416c204a9054880d84079609ce8427c10cc1daa00b9036a8356415aa084e82b1c158c1daa00b906ac8394c0a01056382b18333c32ea073902c7834920ac705630cba8274a0ac70a0101008158c0ea60c87847c803e43e7204b700a14158e0e720ac685dfc284410350cfb80f886a4404b2004d0392827c43e4a0e2507214206e10360751067d82efc0ac602a5028083c940e720ab906808321a177f09650eea82daa19f70b21067d81aae12ca09f501fa839243baa06ab0712433ee19f601478de082ffa19f70a01067d83c140cf207050cdc81354137201650f2482354061f00d501874206e0372080104d18206c3e49056383a88158c378201fa82b1c28040ac600850f8282daa0ac7043302bd82dac03aa0ed5005c81b541ab20ad502b18051a0bbf05df050883d04177e05b704b2827d407ea0e490eea83c343c0a1b1d0667839be0e421ef1071242efe1ff201f50efa879943ab2070d070287274199e03fb839087bc4193905b782db81c8407f60bbf0d02839ba177f0e6f0e4687bd41bea00d503fc83564177e0a1c81fdc17d432ea04d502a483b54111a0905028a87bc4199d0bbf8f7882efa1cdf0221061d818dc1cde0e3f815c872e418420a790e9c82814177604b88737c391c128e011f00fd815ec1ca506378e0e818da0b6f0501079281ce41572090101dc834040ea20ac682efc2d7c0bbe0375028083c94363a1c9d039c82ae41202022500ba87c7412da061d06808275c3642079707208060415020281034087a04085e1f2905df8178439821e6d04cd805b20bbf070106948177c0b8e037905bc8173c0bee0325021080d64013a082105ac83494059a1d250cc08390403020a81014081a043d02042f02db87ca41cdd05b782f0873040c560959044b86d6208670e81029886d9416ca06c50d6282b14058a019d0d0a8341406ca0c050eb287d5434921ad5020286f9434ea043302db82c8435220ccf0414834fc1b0707210694826a43de20b2882dbc390c16d60b29069f8274c0c0f0df10d90826a210371ef1040d4373e0ed20df10712430be3c020c2e805fc02fc0d6e06a106e78181a061f066502bc821da028f056f030d8390c109d061b87a08163c1781056f82b78344e3e521b2482b7c34fc111f0151079c82f021c870a010e4282f24079201f1018983b5401721d59018287414364a0d3f0009c2ea4002503138d80814c406260e430f4e800e43bea03ff0600838043b92088f01e0878043a42049d0290801441b92084901e5815bc1a26061b07ac819640f220c6100a34390e0e021b01072180ffc18020e010ee48223c07821e010e90834840a4201010028837240796056f030d813040f221b31044982ea40d260d3f058080c041d1a009d074e81a343c1a030f0340816c4150200410d2082cc40b6d0e438cba87ce41a7e1b21072140c4e06260bf50cba877d41bea0c05000281ce43e72076906c1838fa062703ff0600838043b9203c10f00874840a42005106e480c4c0cef069d0d4e82a74053a1c9d064e81da4371207210369819dc01460c8b0348805441eb203fb032c80d64093a00bb018b40c4e16d6031304b7834fc113a009d0f8e8028c371203fb022340c4e0a2a09bf069f4367e03aa198d0fba821341e3a098d06cf8721403e203ff0600838043b9203c10f00874841a4205210028837240626088f01e58344c024204c102b781e4411260ba906854367e13a60d9f06b787bc41726004d05d480b4a0c070e6b0026435be3e52004d042c839ae36420e6a86cfc0dd4055e047103a8821641e720e6a8157c7ca4009902d7876280e6a1b9f0e750eb082a0434820e3083a9c34fc0ea60059042c8373a0ea70f3903a980b5c055d0753816b814521b0f0701074081e34371a1f8d07c681c74071a0d87011782dac17b21b89016b838940ed21ee9044081a8419020b41054080a0406821aa10d40875040ea6004781308011a0ea708c106c8836340b1a075304234361e17520d8704c3c6c740d560b9704c34361e16d605f68737c01641b9d0bbf856382efc055d0dcf859486b341b9d02af850e8394a177f0bbf03ea8206a1b9f0b590427433ee0e82081a8427c28041ca60ac707e0868b4060a1d050716818b40a020b2105ff82f040d12084f048782ea419f6032f8d9086c9219f7022105df82e2e17760b5104b48272409520b8b06e442ffe17fe02208729c0e540ac60e53067d8274e1036052b854981b1a19f705b3067f833ea0b670d2905e042ffe19fe0bff0ee086d8407821e01025482a4406c20e7101488130402420f6902d94158e0aaa04f50729815fc04af0d2900a7415ee140205b904b283c140cf20705026a826e402ca1e65046a803543eaa0e650332815e410ee0b210792815ec1a7e0ba9012b421de10ee057b0792834fc0c770ba903448222a0af70d3f0143c0a1c1e7201510e92421de10ee0f25069f82ea4134e0d2904d782efc191f1d2505c78243c191d0257811081554134e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1c8311c0c4c0c460a1104e940c4e390a01f1058380c4a13a709d30238837c40ac60e2f0201837840bc21cc1069f81cce0d120d4e869fc7c7437120e59034086a04150202810e4083204086609038353837fc34ba0a5d05d38240a1a9f04a704e74274e0a620011028a87ba413a60fd101f1837840bc21cc10fc483a7404ba068102d882a04008206290e40830a435d20d4f02c7c36d40852091502d44353e1d02043300b9c39a402e509d382198304c3e3a1b8903b48005c0d0205b10d408006c150200410140818a439020c2906408718413a60e8102198180e1bc205e10e6083a740c06025c8609c1a24182608c10fc486a0405020ac101f1817841a9e0e9c8609c351c04b90603830183c04149a1c5d07144180e1d0200c1062e810a20b6f05b70426826340c0505b78110816dc3fca0fe5015c8659438420c21053c874e4020a1a0506098163c03e203ff0502830041c0203c10f00804041a7e078f85d481e3c0e661b21059283d040ea20a9e82c7c163c3dca099b0d728730408e60d3f05bdc2dec0f1f0a05039986c840e820b2482c7c17840b1e047285bdc2dec072a078f05af42dee16f603b882c7c33ec164a058f05dfc1a2407710cfb850881d0411850c1386ea815543f420b210d488304a0b6f05b7067d82c8435220a3f05df818dc08410cfb867d837840bc21cc107a08213c11ce030f0735815bc1bea01fb050e439ae02920e6a82b7c15bc17ea02ad00fdc07c403f5056f82b7807ec03e208768473c67d43dea1af504738296203f70d3f05d4807ec0a3a0d59050e8394c0c370463030e407ee03f606d50cac8186c0ab101fb80fd8118c055a087680fdc07ec0b9e0e5386948394a03f71e6d00b6825b411cd084f80b280354109d0e6b83fc8358411ce0ba082b7c02d413361f34843bc093411ce0c4c8729c2d641ca5030f8e4687c341a1a08e70496433ee19f60bbf0187821dc091a008d04008108400ce1f2502c7830be15220c2f0480421de04020221043b8125e36920b490de08125a10ef1b0902b140c3e140205b90782819e40e0a19b904dc805943c9201b90187416de08e205b705fa867d402ca0149036a87c34147e087707a0815bc00b108778721834fc1a1605df8d908054400b105b7869f82ea40b6e0dd502aa87e8416421a9102ef416de140205b702dc83c140cf207050cdc826e43c9201b9006a819940af2084f043b82f2407920e6a8427c178439820f5504cd867520b6f05b7045c86f0410020d590427817843982055904cd86562109f0e4304278218e02a2086284e9c6c2413a505b782db86c840e4201fb07238251c16d60a53011281a240c560de102f0873041ca70959030d86d620c570e43064d428fe35220a3e84cdc7f840f4208e786588186a0c6f058f04804186e0c360d3f05d4818dc1a52079702948390438120181054080104050206810f2a8102410a21e8101ea810bc11cd040380808100c11e508e7847382124133508e782198290411cd0637831b818ac0af71bc1058282f041e82015105ff418ae04021b01031580e540aee072104618390438120181061d8251c1c8e057b00fd82efc1ca605c785408010405020e1f025b82f7c053605c70340879543d021b710fd4810bc0322082f04c082ba4000209ab0159814de1f5205368417c080435521d810000820bc09360a868315c18ac16170a79059280ee40e820b0a8315c251c1c8e057b00fd818ac16d602248315c1a24172e088b04e787e643dd204f903dd818ac159e0e410e048060415020041014081a043caa1e810d848387c3602080f025280e8c13020ae906198111a1aa709bb0697838841aa60a2085dfc3d04177d082f8d8082ba415520981016687604105d062b8478803c407821e0105b0828240796062a8543c13c4014a02a9054342b3e15221e010504818aa088f020100008147c180203c10690818aa0af71d2507a0815ea0c370bc901e4807c40c361f2502dbc15bc0c6d061b830d86f04149209f100fd815be36420d3e830dc39ac044202b90e5c829e43a720073060080f0411a20d3f03a9c6ee40d1207328735c08041a7e0ba9073586c840e420e4704a380004180203c1069082fac1c860d9f87a08033408f50e6b867d82ace0e4a02590f9c86c94160f00cd0369418ae08660ba9027c81eec14420e4104d082a040c56068107448266c160e0ab301288009a0c0701d5007a87dd411aa06490d86818140c0601f10d48801341cd60d9e8301c28fc1b3e0603069f80f3e17520d2901ba8118e0d1209ce8417c2124112d03a38ce2876040aca03a28473c10cc15660e8906308009c338a0251047381594105d0d5385bb82c241aa60621027886884037f1be9012a4273e14020df1054b812dc10e60e2b0f0086dc43f520a21071086f241d0a0a85052581002108f07010740825940f1a1b8d05c6827d43f1a03f507c6839243baa038d022e82174108e1b1d04e7806fc1a4f0a1103448349c15f60e250f748098415560c5302f08163436120e1f05ef80a6c1022080f002e80ccc3a8203410f6086e5437e2097e8693c2ea41a4e046307124273e09d208e90d4682a34139e1ca506f0817843982058d06c680f3c01670ba90693838941b0f06890231c37c410e60e1f025b82a5c3c02046281e7c348c3b1a0689057d838943bf200e9002e87e74174603ce857dc37c415f50d238d8081ddc3b6a0d228423c0e54037e0a11042381da4374a0dcf071287e741b0e09f3068bc38bc0bc21cc103534211e360205f70dc4822040d420c81054080a0435421a8102178273c0caf0de102f0873043702058d06c6876040cae098084e7c6c241b0d01bf85b582f62147f07010740837540aaa1fa10590828fc12ca078d0dc682e3413ea1f8d01fa83e341c921dd501c686c743b1a01bf04e782f641e82081b03b48211a139f0a1106948220411d2076906e78273c0bc21cc1068b428fe147e05490de0834040b1e01fa851fc28fc09aa0f25005981d4a147f0a3f045c83b540a02061b02b7428fe0e021b0102198304c1f3a) (ReplayFast.packedGroup 6 0x1d10cc0822841c820a810220815040aa200a700d94022e14021ee103108257416c200d101e083984112203110daa828d41f421ce50061802443da21f4c8047c1c041d02008f02bf8022c02be1f1102c8866041e020e410f7082a040882054102a88054400fe1951062880f041cc20b610ec8825440c42018a80adc23840782195080afc28041d02048104408268401020f010cb081d44014e0b61006880f041cc21dc10daa828d412ba1ce500618045e3e9a0ad90f8486782014f062100918257202cf1b01015082a843a021cd101608260432ba082501a080092011707010d808720413221de1054080a0407c20681022087a0417c2008a801bc1944006e016702bf8284c37021d010dd08029c022e08810e508057c140207e1065082e841142015b0260803ec02410117838083a0413420e9105888350412ba04410540872041e0219610063c188402470fc90090836940a42012b81e087692014f0a0105b080144124203c10f00874843f22052107c880c840242040100538035e10ca095c8025c1c0400961981050986e043a0208c106c886e8417420d61006b814843b2203c107308769434c20c510077800dc11021ca107d08180400fe095d02a88030c0a8209a10220804ac38c1004b8025823041b220ba106b08035c0a4203c10ed28390417c2004b054080f841b2206a10ef08358402361c610077c268412ba00c382aa821941b4900db8380837841e8200f30025820840d020a810e408046c01b500cb83488032c0afe0a01006181c041d0200ef034086a041502028107208720419020ac10cc08048c018e0a0100898045c140200ab0ee08798436c203c1073087804380203a50ed2819843c221a6101b081004086604c104b0802bc173f00df0310403be01e600ee8083c1e84174200fb84ae81d84019f0fc90310403be140200ef006780984104200fb00834284e07020a1304ae8358401ff1da5043280f0401fd00fb85008284402c21dc10f3086d8407820e610f00870043b4a021105b08198434c21c1101b081004024204c1007d8284e39620a128067c1c0413421df10dc08257404c208210067805843b8203c101d287694173d00cf8500825843922040105d0870040f4203c106b08148410ca01208077c1c0433020e4105f082a0407c206a10ef08280401de0a0107408033c01d60e81004083c0432c21f0104108258402c21dc10db08238e07821e0105b080d840c420121006fc3f2412b900cf824087184394209a1006787404396200df0ee080f043b4a1ce504ae4284e0702095d06b0802fe10ca08d88219c10cc0aff055504ae410ce350202810640871841342095d05cfc73941b4a08650fa6428fe12ba05550e72400be1b02035102a0800ba001f0a0101008692435aa04050007416de0b6e0ff900fa877d43cca1d59038683814147e1a91027a82e7c08660df102bf410ce360205310219816dc173a071d078e80a74147e0dd502aa87e8416421a91024e87274017e0de102f0873041e820f59032c80d6418c207e1072c81a040b621a8105408010405021c81050982cc41902011b047142e7e3602043302db83fe403ea069d0efa86a743cca071d0eac83c740e1a0e05014e80574147e0dd502aa87e8416421a91024e87274017e0c9d05cf81da43dd20bab06b78211c0d220a810667872041bc205e10e608046c1eb206630401428fe0b6e0ff900fa877d43cca071d0eac83c740e1a0e05051f80c4c0b6e0ff900fa877d43cca1d59038683814173e0a110601872740ed20f99064e87f641be20e2f0685827cc1c8705e106ff4300e0d120c0302db832743bf21fd902db83fe403ea1df50f32875640e1a0e0505558390c12af05e10d8480a6c17be0e1f04074390e0b6e0d7787fc877d43cca1d590386838141aed0a3f82db879943ab20e05051f82e7c142201e902db83fe403ea069d0efa879940e3a1d59078e81c341c0a029d07218255c393a0d2906b781a441a15095782db8314e1ff201f50efa879943ab2070d070281a2418a50e4382db81a74353a071d078e837840bc21cc107ac819641c861c9d04ab82ea436420797064e8390415020bb10f94816dc1ff201f50efa879943ab2070d070280dac0b6e01f50efa879943ab20a970f00803c406c21b010298816dc1aa70ff905ce800e403ea1df50f32875640e1a0e0506a9834bc093a0e21042481f8439420db084abc255c1fa20c0302db832743dd21b090130810cc0b6e030b87fc807d40d3a1df50d4e879940e3a1d59078e81c341c0a029d014d82f7c1c3e080f023487f6406660ff1022082a041c821c8101854255e1d1209570601c7ca40b6e0ff900fa877d43cca1d59038683814137603cb02db8353e1ff201f50efa879943ab2070d07028100c1a9d095782db81a74353a071d078e832743dd20847037dc2a041c820261037d4390e086605b7034e86a740e3a0f1d070280a74072a1b890694835bc0d220e4307e88255c193a1ee906014255e0b6e06ff87fc807d43bea1e650eac81c341c0a0e2f037f4390e086605b707fc879940e3a1d59078e81c341c0a029d0721811c412ae011b0f808720415020e2f03d683024333a1b010298816dc05a70ff905ce80e7403ea1df50d4e879943ab2070d070280a743b3a0d9d06ff82d9c0e5a02d28509c1c043602053102db87a740072069d0d4e81c741e3a0e410d208660408c20a1284abc6c040a62043302db83fe4073a01f5034e877d4353a1e65038e875641e3a070d070280a741c5e09570630839641b020dff0fec815cc0b36067b073a836ac0e2a02168721c16dc0c470261064e4211e360205310408800440b6e03db85ce87a741b3a059d01ed428fe0b6e0ff900fa877d43cca071d0eac83c740e1a0e050189416de0b6e096504fa80fd41c921dd5078687814147e097b0423416de0e021b0102db83e740bea0b010180879741cba1975026a815241daa088d0482822740cba0a3f00f48188c17520e43040dc6c841a5205150f8e807c408c50e43804e83d041c860b97040d8274e0e42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4910460872c4330200b70fc44080e0e020e8101a58124433020e4105f082a0407c204890ef083c04007e0ba10e608080a06970a01020087004064203c10e9087f441a42092106c48188416120e2081afc1c041d02035f022087504150203410720872043d821981078081c24007e034b0fa040d7e1a820191006187a8406660ea081b1c6a2406c500c385008238419a204dd01e0839843c020d21006882374339a00c30e72836943e9a1f0907e48288406bd034f838086c041342034f007986e243eba02ed020482a04008204410e04869441a82032b02a040d3e0e020e810748815a41a8204410ea082a04068202ed0e4087b041e0200f306ea821243712095d006e818041a02034f07e8835440f120de1017740d3e007e1ac101a5c2e841bc20d91066083584018608650ed280d2c0a3100f3807783404164206890181c0c0c13e200f301a74025e012e0a448177c28041d020651077683c0412ba196100918188416c2092101e0874841a420321017b403ce140207010740803cc05de02fb006f8288434120209017187b8405121c89007f82e0405560e410540832240912071106e082224005607e106b0818041612062104ae80344057e00c2807fc36441ac2095d007f8030a05c70a010171823041b220ba106b080bcc3e120f09016f818040e0203370cc080a84017d02e3817180aaa01bf0d21050480f043c020b6101b080484098200df018f40bee1d020081017d80c1c1d0202fb0780826c402ce02e38e048010408121f5c80b3c1c0405561981046080fc417420167054080bb43eb90167822082ec41a82054100b380b8a01df009300e582fc40236001b0ef0803cc07c20be102bf80aac11820d9101f882e841ac200ef002180b0a0397057f00e54054e02a608f080e5c1c0403961ca1014f827c4057600f3004586584051e0b1104ae8041c1eba198107208060415020281022087a04040e06010df08064a040f1b0106508664411420981010381a4415120d408147c3a041e021de101f082f84055608c106c882e841ac200ef83b0813040a4203c10ed2803ba0117008b045080a3c059600438509825743702012306c8818841ac20043006840afe1cc20a348147c28043dc21dc50310825741d4200d1073086d54146a0cd101474022e1d020ca100e88180403260cc105d08022c057d029f80f8837c409e208f10578803c407820e610f008769416c21a6102f88794416a2029f031087d841b4a095c8049c15fc12ba05a1004940a3e01861ce50f5086f143e990093814580f04062200a300688398436aa0a3506688030c39ca0d610e588364437020681000d82a0439421c81004940a2e3b4a0b61031081d7436ba0da4801bc20841e82003704f8807c43de2057f04ae80a2c0fa21bd1031082d84051d028b82788280411e200f1067880f043c021cf10e0082d8436c202f10090813041f9206210d0880584051500378238800dc0d2201bb04d082984043606010fd0807ac0266019f024882574024601a3008b80f0437c202768099c257402460133054081a04020e1ba1008b86f8409820266804bc398434c10117808b81884146a009680f5c728403261be10660807ac1cc20a3504ae8045e024600c3008b81882043707010d80815fc04361ca10f8881644194208a1006587b841622095d0cc08390403020a81014081a04088203910f408041c0fc2199104c08023c396202c10e7281a543b4a055100d74023e102200110dc083f843fc2011700474032e14020701074082044002202430780819443be21c81006582574150201e7034080e441bf204a10dc08740432a207e101e083f84074a1da50ff087d3439c9021b810d86e840fc202a105d08067c03be06810540825740246013280efc2574024601de80cfc1c041d020081058881204033e198080efc204402660a81035087d4403be04810dc0872c439ca0a35073083d4401a200a68099c3a0439020f010cb08188401a201170021c3984146a00ee80efc20440022039107f087f84022e062100fc81d8409821d91073080e8438220c98808bc280416c200d101e0839843b821b55051a8045a0437021b005fc041c12b9021b874081a040b621a81054080104050206410e4082cc419020481004083c041362195d0e684041e3a020b810e58873943b4a0a3501e0839840a4200d1009081304020e086506b0406ee14c2057f00dd407ae14021e110d3083e8403d6021a80ddc257403760491005f81804034603c1044880c440a4201df00908010c02660881043282e8419020d61014081e8435020b8080d1c280438020b6102008068c0c421be102608064c06c20af90f0086d8400e20f0900b04068e16ba0122805fc6c0405421f11044081a8412620c8105408010405021aa1032082cc43502195d0e68874041b621b310e5880cc40982098102908760407820d610ed2802fa037701bb0e508068c0c02020e8047c1884040d01a3850081c041d0201930df083304147e0fa100f5819443da2198100d18024417c2089101f080f043bc20b610780807ba03d70a010065807aa147f0311051f8698203770a010380822040d420931064082a04008202810720802c4354219b103208720402620b310d40830443302195d03288284c01961d010dc086e840376060100f3808241f42019301888698437c20a3f81e08398416c21d910310804843442012280ddc6c041d020531040880044332207e104c083f8402820f3101ae875741e0206b106ae818c41462055d076c400de006e0fd103e886f440c420b61006880f041cc203110daa828d419a201d704d0806ec0ca200ef0fa6828fa037701bb0043812043942095d0049c28041d0205550061873941b4a1f4d0d0c86f1435a2060102c883c043b8a0092801bc28041d0200370047818043f42019700dd812041102008104d08021c1e020151005382d8401a203c10730877040a421b55051a8048412ba0865008bc045c39c900a78cb08029a032f070107408728403261be106608065c035609a1004583c040da2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x981014880b040d220d40828dc3f240f92051a827bc13dc0a1d049f8d8086aa413020aa101308150209e70429045480124015204f2827bc2804040200110f948141c09ee1ab101e083004093e0b8102d88108c008206510598830a435d204010454811bc1c1200a902d487aa410520ae9020d8000205ff02ff04144117e08be04a2820dc6e2408560b81039486a040d920281079083204356208c901e0873c43b4a0b61025480bc407e60fd1020d8718415ba09a1013c86b740e7a02ea820dc6a040846028103d48106a08bf1c29061482a0400821aa102d8810bc170208490dc486b743d520829034480e2c0a4203c1022f4112e1752044a81c1c36a43bd1044b83808080404421b210694814a4125209a904148660403e20e410e0482a04008201a905d8870a43452044b0f548116c0706072902298009c3552005701e582d8400a203c10f00823c40a420e010de480004155204f10d6e8219409b2051902e48272200af045f01e08148407161adc81c1c0e0c0d5204528221c1c0436020de102f0873041e821ca5039486ca41652044302178015c3d5207e10424810ac0a5209290211866043c8a0e410ec082a0413020bb1019f4015e15a2005705d486c841a5209a90414807c403ae0a3f01e582d84078207e900674075e03ae1ca907108391439e21a550067c7ca402d21b708007c02a4014900578500810ac3f5a056d027486e2435ba0829002b8221407fe0c01070080f043c020d210188801440796000f0e54868241c42067507688188437c21edc802bc1c0400ae042300678058c09221ca90cc08390438120a8100208110403520c090e14868a43f82003f0fc480774338a0026801fc6c041dba1d810214822a413020ee50574805c4007e1a090710800641c120add0199826a2007f0201069082914141203c107308780418021da505b0812a407f200f10000800fc1e9a067502788188403921be1021c87da401870c650ff84033e0e0202010d8082d34099a0a3f01e586cf4167a04910e5482d8401a20051019e8660407820e610f00874f41c8203110478828d41c020f91069e82a040822053d00d4824f4027a1fc10f1e838f40c7a1a3d051e808f4387a0c3d021e820f4007a1fdd07ee81f74019e1f890e5887604064e09810dee82ba417ba000101ee83d343bba04f1046c878d41bb900cf810086e84004e1edd0d5482aa4000100578d808194407020f110714818a40bba0a8101a081a0433ba1f8902c0826043552068901008015c395200cf04d4838241c420d2105048391407821e010e7881384180200f10d2a8000415520329027881a9406aa01a48067c0504338a06b08007c2804179203c9024280ffc001e0c010102838043b7203c10730878041a420a3500288288434121f0905848033c3ce90163850086c0404420163002b8108c01861cb1076e8760413020ae901a181004001e1c010fc2804041e9a03c107308780411e20521051a86f2409e21e1904e481f2404aa0ce5046c40d0e040202210edc87824135203430d0480f9c1a4203c106008769409520001019383d340f9204f10f0c82722068707010e5081fc43ed2018901a182a041c8219810024810a40f02026304ee40d0e1812199d01a14030e0e021f8906c08009c33021c090020868a4338a01dc802bc280404021b0101108194407020f110200838a438020101031480f043c020a810188823c40a420e010de481a043f121ba102c082604355200010554813c409b209c902e480954330a02b080b1c28040e021b0101108058c080206510edc8108c14420d21052280f041cc20c010ed282d8409521e110d3080fe400ae198106c087e243b02032704c082b34018607c9057481884139200910584878643db90057872087024150200410e14868a4007e03838234838a2007f0221076e800fa03af070105d4834a40a5209290414866041c821c0900c082a04008202810e14868a43d021add05008075c080201638e0080c8407821d210690824841c420a210584819d40c4101d78110876e414420d21052280f041cc20c010ed282d84095203f90234838a40d52003f8193810a4159a00c303e483b940c4209c905848186408710a3f850081c04169a0a3f0215834a40a52092904148660407961c0900c08034400a20921002080a041cc21e010e90868a43d020a35070080c8408020469071486b743b720327810086c0439621d810f3a826041e9a0ae90000428fe3712068904144021e0dba056d0e6840e2e098201210df081724081500c387e486b7205d708650f3a408fe078208f081a1c1cb43fe1035f81e0876943ce90363838086c043ed20363056e40d3e0402022103a486d24169203490ea4835240a92094900a4879241c921bc1032486924149202490e2480154069e035f07e88036c1a020b2101c7c0e3c0e020e8101a180644047e02eb075082574003200c30f5040e3e0ca2038f02f08358407020f1101c58021c12b9038f8509828041d02038f0424825740c02008706a080e2c088201c1078883e241502028106b08720435020865078087e24024219610dd081484147e0fa101e0872a4380204008043c0644070a0ea1017bc006405ed00db8d8086e24017600db008d8720413220087054080a040882004f0f40815fc1a8208c1050980c9a06bf035f001f83404371201d6801fc2c84007d0123833a8048a007f003f00b140bde14021ea104708334407820e61069087e1405ed003f8740811043a820a8101a0802c439021ec10780800fc17421cc103448284c07050367800c8257206bf0701074080d7c03a600870e3083c041a021961059080d9c33020491002b81c241bc208c106c882e841ac2068901a380a9c06e60ea1019981104108201c1054080104050202dd043c833643f021a810e8083fc406f61d8903c080d4439ba007903788265206bf0dd5042486e2412ba0601068080d7c0cea1db90101828040e021e890145833740c4203c100688248406220e610e9083e8435a20a35019086e8419821a19020082e8411b2) (ReplayFast.packedGroup 6 0x2ef0680825740516011b0e4081d2c1321028b84108054405161c85059b40bbe102203950f7480c0c0a8a1f51054080bb4390202ef0fae41d7e0ebe0631003a81bc412ba0555058d82d1c13e2074f041080544166e085f009180e4c0c4201170490876e43a420113019081a4a166f0d01001b82cdc190a07070145823c401e203c10f008700436c20a7b045b41d3e1422074f06808046c390209910ef082a04050203e1022081a843d020be10163872841101074f842f811c40e9e1b0105a182a0405ba1aa10320821e419b209810cae801e41056098501c280a9c0b621a81002080a04166201c103d580b1a10570e81074a80984069d02a7838086604054e1d0105c08364439b907ab8e5081fc4155e060083afc3a041022075f068082c840f560e8104158284411c607070445823c407821c0102898129c13e21ee903b1809841d2a038e8471c3a04390a01f10642827c40ec60e95047181a44069d076383b382a040d02044103b581d8c0e020353016380fc40fe21b8105c081804142606ce8471c3a04092a0e9505a880b6c11a205f10cb08238a0ebf075f02bf82c9c1676057f01514140e142e0503024540a2e02a20a610383823c401e203c10f0080a2c0be20e510f284122e085e01e9001b42c8e08621e508281c140c13e201f102178168c0afe0b228281c140c091605a382f087304394a0d6105d08193c012700930e304122e0afe048b072082a040d421c610093822840b4600c68245c122c09ee0b408245c7184091608a100bb8168e190a009384d08024a018f0e8100bb8390417c20a8101f081a843bc21c6104ae826843b8a0f010cb080a2c078208f1038340a2e16c2028b0063405de0e0e08f10578833c407820e610e7882d8418a202f100518048404c203530ea080d04168204810e508257410620fc900bb4049e1d0204810e308122c03a21dc50093429ee14f605a3027d827c20a6705310098814cc08bd0af3838a82bca0a37051b01104112e342a044a80a9c2124110d02b78fa28280a09ef04f701994280e13ce0a028085c042c14ee064f03408182c09021c61054086794117a09a107208286c380a0355015b82794039204f100a9827420f5f020100c2830b40f5d09c7804087ee20a671eb505184244e3b020980833fc3a0410220d9104bf811a409121b39054080f840c520abd059c821a438c21c5d015e4291e36020e810298820441b22097f024482a0435421d6906b482af4148e09810134867143fea029506b680af213ef0c3902004112e1d021b6505b280d943aca044a81c3c0e1c35810457825486f2407821e010ca8870d408ad09ff828c81d74098109e785008279c12ca0f05033c81c1434f204d500b2879943eaa1eb907328199434ca057904ff83c9413ee1f29033f80884122605330d5887324119219a504e380f041cc21cf10e9082ea438ca06e10dc2812a4086e1a610eec83fa4134a0ae104e48259c1c320065027887e940f060fd10d0c87f2413f61a1906e887f24397a0355023280b640caa0fa50dd083e64194203710240812ec0d4205270cae41f2e0db205188041c1c0408d21ff5050a86714197a00ec82d3c169c0e01044b822586ca2068f09790fe24221e0fc21ee9044340fde044204a901fb81364139107178cae836c20fd7037f020040b3e0b1a02cf03778163201af05310720806041502028105d880f540c4a195d051886cd41e9101b78e788191208970e81029881b14358a0ac5016287314198a044a8043c1c041d02068102d882a0400820e41032087204166219810cae83c04095a1d890f6c8021a110f08c10d908221a0fb70a010100823e401f206a50f9c41fce028204bd035841c3e395204008293c2a040c81075b83ad87214179203c900f883214090a08850293813040a4203c1060081c3c140207f3004287c141a0a07da83f9c1fcc140201b702fdc17ec349207da8293c149c3c921bc105248035a0a4f0a0101108149c140207eb038b8341414f207da838bc17ec3a720073060080f040a4205190432822f20bf705fb03edc1f6c14020201011081c5c0e920ff901a4875241a92054904a4805241c92064903fc86fe413e200d7026080d1c010605210ec880d8407820e610f0082d843c221a6106288704407f20a090db0817c40f960a0103eb828443642026103e180d3c01b606e683ebc20840fae0d010390815aa0f8707c303e982084009e07d683e9c28041422034f03e986e24017601d3002581f3a009f0d0102b5c6e24006d00d7805182d8407820521006b814620b4f054106a080d440b4d04fb8f74800da027700bd021c412ee090204bb06d8413be00821e550358412ae1d021ed900108734209970a01043287cf4116204c507c280a6208af0ea502504072e3602053106c882e04003a0db1001c8657201270201011086d2406921d490e248024c039503f7811086b243b4a04a90272827240f920da4822fc75a41ad202690ffa4112e165208c102258117c374203f7022b826a4099603ff0600838043b9207e101e0878043a421ea90290801441b9204aa8265c132c04c204ef0f74836040b02013b027d82a0408820d4102b581c04009e06c10dc480e2a09f707010d80839043542198104c08270402820d4100e080a0435021b810dc4813ec071708290d6e86b041fa2038b02908764406c202f101e0839843c021cf1060083d9411c21a610504833c409ce0a810220815041a820191017b81fc403921a0907d083cf409e102f783a280bdc06c6035502af40bde0ca20385056e80d5405ed04e7810086c04354209810d54800041b5204e6809dc1c04360204890f6082a0406820e410d508750402761980827dc13ec0e0104f781a08750209f70e4101c48660208bf0a0102718117c09f604f702f28104c13521f29028386e2405fd0413820981c04040208490f5486b7408b604f30e14830a415020041072086a840b6208410fc4872c40d12038b029080f04180202110558812c40a1e0001024f8660407020729043281b241231050f8d8082ba41b52))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb04f8404de0402022105a8879440d7219f9031087d841a2a1e5900908148406c203c10f00812a436c209c90cf083fe406921d4906a481524129201490724819240ff21a490124827c4150600db806d834020a370201054180434146e06d70468817c407821e01025480d8409820121028d82ef206070a110181804dc0c020b9f0465807bc119d0b9f8687807bc0be21e0101b08130402421be105cf404de14020ad1009b8061c03de08d104a8817c40c8a03c107308780439e21c01047082ed4350a03610722813040242037f03b0818843ec21a2104e88205c1d4208130506821ea06ff0701074082e840222031b0cb0878840d02037f05408078c1c8200b10e40812441e021981050982b8a026f013701d08208c02f601ef8f288098433f201ef01a74036e072a09b303b486e24006e0261006d8074c012505f38100808840be60ff90da482d2406920d4902a48252402920e49032481fe4349202490191827c40afe0b1e8191c11c406460a230141866943a4209a502bf81c1a0507024705d080a0c1baa1fa10590806540c020d010f7481fbc021d05f382f9828cc0aaa1ebc849dc1554357903478110805e40d7203468267c1c041d0201d50d8a82c5411ea00f50fba82354099e093b02aa80ef20fb70ba903ed4064e14020da5046c81e141869012384248180412ba0123031086f84161201928489c6c043f1203b704894165e10221dbd04ee836f418621c3102de8165c103a042883fbc39e437c2097903e480952012f0fc90d22866140c420b090d688025c3411084381c087604108507eb84e4818840f921be1012a40cfe0a6203310764827b432ba0a310d9a80cfa02ff01a905d8805fa1697020106908391407821cf1060080f6434aa000105a5871e4337a1fa8860fc2884183e1ce4822bc280409521bc9022b80f043c0200610690804040fd50c6f850081fc43412037f0710810041bf20ed1063783e841d4a0019056441fbe040202210da482d2406921d490e248015437f200368225c3a040a620d350db282d940d8a1ac5056280b141a0a03650eb287d5434921cc506628110c089507278393807c40fde0b2100ca81f54171e07f683f7c1fbc0d120907029d8140414fe019b02978152c1ce203c1035187f4411a2055b01008088418860559023482edc0a96029107388113c08ee03c10054831a432b2000103f482344040a0837073086d1409be0f690ea286d54146a0a7500e481464097202d5009a8339419aa02d9063b87de439620da501e18123a14ff0201011087d1414fe0221005480e840052195906798276c35621cc905488669407820e610f008748409521e1106f287dc4134a09c9034c813c416de0ebd037b41c9e364a072705778055c390a0bc901e483214352203ff00018081407820e61044887e443e32026105478017c0ab2195903ad8340a02af0689028087ba404c201570e6a8341c0aaa0ebc8637c1fc4094108bf82e487864056105d781aa81d0a183f0c1f050040e0e1552038281c3c1c0419761981072080e1c1d0208110e0480104345209bd043482944057907f3838086c041c821aa10cd8835a4036a198104c0867140fe60e1506ae81bc41d69043b838083a041022044105408390401621d71031482af4330206b50e2880e041e62043b0fb2802043d6a02bc864bc28c43d6a01bd029a86f6209df07010cc08008c38121d810ce2813ba13cf070107208279c0e021b0107408390401621aa106b487204330209810780812f4338a0f310e368385212ff03410f60825fa148f070104bf811a409121ec1052382a0406820e410ea086604192d09b78e4082ce40e020e810e30826dc090104b3825980d820b970a010100823e401f202b50e5a83014000a04b5045a8172c0bae1ee90424822fc0a421d91017880f041cc21cf1025486b8411920c6f073880be4110a03a1005a81f84090d08bf811081304024208bf01108318c06320585005a831ac0fc203c102548121a18c70c6301108272416561ebc8243c092c028a037102438088413921c5904b98035c0f7509738298825dc12e604410420828c4150200410d9a819041662195d07a4423de11ee04c084f3c09b4330108f7828d804820a17068906f8879420f970df10051836840b420e7100288101c3c020e01050140fde04421ab1046480f0439e20b61025480fdc05e209c90dae81f240f9606208225c3a040a620d3502254307e3e121f4c81e1c1c04044205310600808141c021dc901e0839843c021d2104788148411a20045051a83344046a1c3506e480f0c13921c5903e4813643a8a0de905c78307a140702010cd48280a126702010110824cc0a161c01008080f043c0208f10d5883804379202910738823dc139219a904f380002118f0a0102dc83c140e0a1a79026a839941d7206650d32815e4118e079f02c986e240442091f00bc8162c00ca0c0700ca81f54171e0be28603c07a414c21d250dbc834a4171e0c06848fc0884139201e9053086de4123e07c90d5e41e7e0442079f04e486af4165508c787e882b84118e03a10110807a417ce022105c780eaa056f02b701004280e1406000085c7c2e3c17860bbb04918245c182e0fd10090832440aaa019502ea86af417ee0ebd05e342fde35620a9101e087804074a0211055882d8413aa1f710fd482fdc1d7a0626860bc280403d20c170500828ec123f0a010d5882a4407821e0106008769416c21f710db887ea4123e067903828080416d2000103d780b940d7a1abc80bfc225c0fc21d810cae8008c067e0331055787b641e510503800083d3409e108a782328272210f70201011081d2436920b4901a4875241a92054904a48792437820a490e248015437f208a1043d8229c14c206890410834041a5205028453c15fc114e039505a7827c402fe085f0f7482a8c10421b21050880c0c0726069101a78216a07270393059182572060709a1018142c8e0246062105b080f0411a20b228453c34040a0608a6843dc3a041fa2087b03af826840102057f058d82d1c13e2) (ReplayFast.packedGroup 6 0xfc103e0834e4345a1ed50d6a82b54060a1d050716818b432b20559053186e240e4e077e80a5c28040e020e8106f08178439821ca500a58112c0d3e0e170d84824da027706ed009d424de17be029b070f80884126e017902418028c16c203c10468836fc1abd048381108120c11a2095102f880f041cc21e0103708275435c21a8501b0824ac04020001028b81a640b861ea500ac81f241b7e076903de4170e0b860dbf8261836fc115504838f2882d44086204950f528170c09860482849bc0884126e09c9025486f2407821e01046880144179600a3024a87944113e04c3021886d440b86048386df8120a0d3f0a01038083a041be2069f071782f7c1bfe0d93068d82d9c18fe0807011082e9c0a4609c9044f812a401320dc9073c80f041cc21d2104788148411a20a350d388772416a21af90fb08095410660e1305b14148e0402022102918280404021f450cd480294194e0201011081fa4343a08f102908234409e21e5105a882ee433f20cd5068a825a40c421f79012a8034405ca0ce50730828d40cce0b6381de811f41b7d07df8461808dc1bce0da7059986c240fbe0fd105b1829841b4205a10e9282ca4359a0859023d8188416c200d1002880f041cc21e01047886ac439f2034d070086f241b46029683efc1f7c3a4a0b290d66821641782047b06a386d6403860de102f08729412b21b890327811fc14e6022106758088413960179001481ae43ca208d104a8817c4188e03c1073087804059a02f505b08776401e20a910052838cc0c420daf07e4821f2139709cb050083a040442095302058227c189e0e570468825440be203c107308780435920b610f088698407f200f10310801bc0f7d0e5781108794416a20e570cfc8258c3d4a1c2d05b08034404aa03c10730823c4008a0a350278833940326087c8205c08841cf2040b05a8834543ec21af904e4809540952009906e480f041cc21d21047886ac4146a1a710ee48384c10f9040b8110823440be203c10f0083004095209d50078827241a2a040b043e4254e044202cd04a9822cc1402070107408227c03fe08d104a8817c407820e610f008700418020f6505b08275418a200f103108658433f20f01004082204125e07c9043e41f7e14020f4103ef8191e14020221001b8191a1b470de102f087304099a0b4d04ac86d643712047f0327829cc1b46006f84a98286c16fe087d0166812940bae1e8c8205c08841392040b026c8056409e219a90554801ba1b4f01b90400800dc08410b33832482cca1bcf0a0106128388a046f0a01004287c14006e03248711c2804084a07f3801b8349213cf0e8104f380a240fe5003787a0800da14df0a11062b837840bc21cc10e52829bc1c460dbf86df808da0fef0b610cbc818840fee19f906f380d821b7f0dbf0dc4834a41b4e1b09066b8174c00fa07e30e308120413421ca1050b807240e860b2d0517877140f5202170fa08381c0862092502e2807cc0526195083a1c0d540e8608f1007880f043c020b610254817c4014608a6850bc0884065a0a17059680d541bd60dde866bc1d6419ae0e030234837bc15a61c6104d08377c06aa1fbc8129c39e41b420b51046880f041eca07450129436ee366203c10290809521b1f01a90350871840c6a1fa507de436fe0442017906df8363c1b750a17850b8049c085e06a1064082a0405020e410d408018a1b1f0d2906c78184c1ae6024d04b586e2414e60a7704a98193c3bb20a1b05bf811341cc2079903de828b415e205d684b5c0934371206b900148254c12d6044c8537c2804040208f9007c80ad4016a1f35053786e241a520a7303278254c08fe04810e308286c16fe08b50e50826841e6a1ebd00a28072406aa04a100ad87a8218af0c5705a38352c095d06438110805e436320319032180a4413fe05ab0d588732407820e61010882d8438220411031081c64163104af850080804095e08f9007c802d40e3e0c5f05c1835fa136f04890d9c82a0407c20e4104db41f2e0f960a0685a3c0804390a0bc901e4807c4190a04850442834a4168e05bf05008080411f202b50f9c86e241ad600a305b080f0432a20261061f8074c3e6a05fb017342d1e361201c6862bc3f4417050b338100808841ff21b4905a480d243a9205490f248392437821a490524809243892005505998315c168e0fd1000f820840ea201c285a3c2d1c1042003780a8800da168f1b8905a3827c41e7202610587813c4390a0c8500e9803bc38c10b0f847880f0416c200a305c1c6c2403850b3382f0873041e820b3306b082e8410420d290dc4829dc0c9e0a7305c182284161e05a3024087184390a1ee90e508268413e203d7014f400de14c201c28261c2134098509b38f74826ca0987004d0cc6826340986037484d9c6e24072a09b303b4800da0987072102674229e04420b510f2887a94114d00ef84d0803ba0387020101108071c01421f21064680be435621cc905488232407820e610f00873c416c21ae102f880bc4038605550dde4071e1402020102f987214179203c900f883214090a08850d488071c09860a1102638280404020a3704eb8036c10fd0a37810080884072a0a37027183fe406921d4902a48252402920e49032481fe4349202490dfc82fe413e20123026d86c84060607a28271c138c0dae0bf50cba80fd43bea1f7506fa87ce411a205f101e08780409520361013080fcc0b9504db8100808841ff203490ea481524129201490724819240ff21a49012486fe417f209f1009186c84060604da851bc28040402022105b080344146e03c1073083fe406921d4902a48252402920e49032481fe4349202490dfc82fe413e20d2102908234436aa0a350d90804843ca204310450803a40606084904ae8180410ca0c1f0687876e40e1e0e208261c130c026e0b61051b80f041a9209490fe88036c1506069a809bc2804026e06450081873c419ea0a83077a81bd40a3600308541c280415060c67006dc080404420ff901a4875240a92094900a4839240c9207f90d248092437f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbb046b8196c09fe04e90f60822b41502047d01a082e8c1c821aa10ea080d4c379909eb810086c04045a024d0234827ac00920d81065d8235c3f5a0849024487f54158207bd022682a040082028105d18390435421f810f1886a040f3207c704c082ba400020f4d027880724145a1c7103c08244c04fa1c310553814ca13d71b0104f58260c07020e37074081a04091203170fc481e243582044d03de86eb41aa20ba3016d81e6401020a51038a838a41e62077f03344260e0e020e810cc083904381201810eca829cc15020041014080d043f5a04e9042481a0437620489078a87a04081a07bd022681e243582026905d18085c13060799004083a540aca076b0ffa8009c18d2000f0489427ae0e0202010d8083a0413d619810720870243b2a0a81002080d040d0207ad0244870a41e2a040d03de80eb40f121ac1013482ba40b020171010b8260c00021f890f7083a5403220f4d0e588313c3fea013f0634820740f921a990454836ec07b101cf821680fa4039d0bd3874082654179a1c6d0fae40c6e193e02da80d3c1104034d07df838086c04072a07df02d682fd4335a09ad00d6867d402ca0149036a87c343aca01050f5680c6c006e0058818dc284406360ead0fd086c240da60bdf014d838bc1c3e0bd3068d80ab4038e0fd1005182d8401a203c1073080c44146a020b036383784099a0b4d0dc487ba40d2a01c10ea080a0406821a8105a086e041702035b0e30871f439621ba10e50826843cea0dd90f6e4071e038e05ee868dc24cc08d605e10e60837fc1b260d1b063f813c438fa0e0b8100808841bb20aa900008382c1392089f0254802641f9203c107308148411a20a35012a82d4435f20e0e8705c0804335207c900528382c1a2a07f7062780f040fd205210468809543ca2027b06728335401a21f790730879a405ca0045051a830d43e79031b8fd280c6a126701950e52824ca06371b0905e980c6c0d5a1cc100e18002a06370cb1018d42f4e0ed21ba507cc80ab4155a1aad00f8811ac17a5031b818d81bac155a088302aa871f206370fd1008d8071c3902045104c881784394a0a81002080a04395a068105d883f6407aa07e1018d8721400ea1ee900e580ab438fa0bf102aa826541c5e0dff0d5641f7e0fbe0dd502aa87e84032a1a9102ea813d404660de102f0873041e820cad01de82f6c10fa0e8102988153c08fa1fbd003e8236c1c3607e1023f80c6c1a661aed0d4682a340d0205b10cae82a040082013100e282cc41b620f4902c886cd4192e0f008119c22f4046601d5007a87dd411aa06490d868091c1be2046a8119c08cc36120ebd00a7806e40dbe006680a7c2ef43d7a014f008783994049205f28087c043c357a05f38100817cc0c7d010f8f24869240c0209f103b487ba4021e0ba102f18071a029f095d0d5e811aa0467023706f38369c046607690dd283e64029e06b3061d807dc3f321d250235c070c08d501f7850080884006e01f68119c6c24023e02330d24809241366041684e1c00dc3599080b8faa800dc16510417820b81ace3c92003704104105e082e0725001b87e62082f1abd001b80b340386041685adc2d6c038509b38238808cc0402022101a4875243c921bc10e248015437f209b28119c28040466087d0d5e800da0fbf022103ef828440d661fe507f281f9405721cb90cb28141438420c21053c874e40c0a1be505f287794101609c303b486c241ac6047307e886e243dd209e30f728042c0ee506b38500808040d660a63047d837ec16661f050086820141dea06f5062b80eea16670a0105998052c084a0005050f829ba1bf719b904dc8052a11f700f50fba8052a18af0a0101008315c02720c5503f686964021a0805077a81bd411f61b090dc48070c1fa200a3006883984146a09d90f8c837ec09960bbc862bc2ccc02960c57050f4298e1a0a0c0500a541ace04020221005087c84037208010d86810143ff206b30389c24b403b71cc100ed41ace0d6601db8d848209e05f206df8d5880f0416c200a300e14052e14020b3300a587214179203c900f883214090a088501ff83004040a0e010ee480f041cc21e010e9082244025a03110fc881cd4356205210daa828d413b21f190028837240dbe1cc10066878b4104e044b00ed41b7e0dbe071305318112c16250a638500807541f8207c1069c868b43daa1ad5056a80c143a0a0e2d031686c9432b207690dc48230414c6010f002f81ed40d220727067141c4e0e26044b03c341b7e14021b09036f8303c191606790382819943e9a09078e7286af20dbf0a0103ad81b7a02970a0100a58241c0f66067903828399c17f6022103ad81bbc06321ab101e087694095209c9020c82d5a0f6707b302a386c2418e606c683bfc0a0418f907b383d98230432b21b0901d3c0e9c0efe0adb03974241e120e1fe1015b82804361203a7049f83f04345a0e2d03168359c075d02b78500816e41e0a06790382823543eaa0e65075c869940af202b7039281da43612066f039f81bbc0e5e0e3b0d5880f043b4a0b5785ab86af20cdf022100bc81cbc0cdd02b78110837c4074e02b700bc8320c0e5f072f03ad40ade056e05530d5887324152203c107308780409c20c0101ec823841aca0211037086e14095209d5028b8784434c20c510e0886b84350a06e90fb886d840be208c68123c133c00990c73863981dfe1b4205a105498359e140201d507e081f041a721a2d0d6a82b54060a1d0506b34241e14021b09048381dfc048e03a10d5887324152203c107308780409c20c0101ec8769411c20d65010881b8416c21b850254827543c221a6106288704435c21a850eec81ba43ee21b6102f881c2c0b260bdf00ea83f040f820d390d1686b5415aa03050e82838b40c5a0d67072d4164e140205b90782869e411aa1f5507328164c118e041101e380884140609c88385c28040442070b02088356c0cf20705046a87d541cca072503b486e243dd20e5f04e486af40f920b5686b3c3f440e4d077f850081dfc08960d6683bfc280403aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a510f408209414ee0a7305408010405020341034081eb403520bb10604870a400d21f51001a83f643d2a0025038083a04101e046903cc8107c39620381046f81ef432ba198100248374c15e6044d03bb812ac19720f01003c87e54138d0af3810083a0415e60dc30780800041a860f4d00c88332c09e1041f8740839640fc20d81001381134075a0715079883bb41e0207bd00608107c1ba60e2705164381e15fe022f06f0817841c0e022f022582f7c05360e1f03a3836dc04c2004d0116821bc18990dc3811082aa41b86017902e48365a10df086f00c8800ac175e0a0f0e5887604070207bd06fb81c0404020e810234805f400460ae9000083d3409e20ccb022682124197e03170043834cc14e606810cae866041502025f0024832e40e22008103b34332e3c32035f06278227c33520cca81afc19d41f92035e8011c6c041d020981001186a843d020491002482a04050206810244870a400d20991018b8374c089a0af3078087b8406960c4f0edc804fc09b207c901afc0d7c1a550af3810083a040022196104d880314015205a90052839541b860001028b83d34335203c10203819d41a550dc3810087d14155204f1026c8370a005707010d80814c4055206310fd6800543cfa04f10699829cc0056068102d8807b41502004101a086a8402621e31059887bb41302058106fb827b4067e0a310226870c403920c310579828b210df02010d80821bc0fc20d8102c08113411be0ad700e781e6409a60a81034081eb403520c09024487d440056056d03de80eb409de0651020f828b41c4e0dd3006087f043fe20c650f288234412a208d301e0839840cea0b6101fc80d2c0c421be1009d4107e0402041f00e482ad40a05086f838086c0408d2080f03cc821bc01a61c810228826441cfa1de1053b82a040082028101a080f843f5a056d034086ec408120fd9078a87a040c4a0479020682f843f1202690ec080e041302198105e98159c00f21c7106184034e0e0202010740814c401a60ae900008244c0c621fad000a827b41a660a73001581a040b6201ed054080104068200b10eb4835a402621e31059883f543dda026902b3828c41862033f06c54244e0e020e81048986da4009200c1078087b841bae0c4f04d083bb4027e07bd0cc0813640f920e4100c0829cc15020281042481a043d02044d0fc4834ac025603268489c1c041d020711048982a041c820cd90eb4835a402620d43013483c04136205670062822ec1852067d02b6821240082034103de811340b621a7d07a687e24186204f101c080724025d0913838083a040d021bb10604870a4005603170fc4815b40f7a044d01c083d3409e201c90f0c828b418960f010f708350c113e0fd90cd480104014a1c090d28802a433021c7104894034e36020e81006982a040f6206810e14800ac3f121fad0ec080e04130200230d2881244009200410388810241fb20d43078087d7432c20c9f04d881f640aa200c5024a802a416a208d104a880f041cc206e100e686b8415c20fc50084436de0e0204e90d7686a34151a02610026808b4189a0db7053b829cc0056068102d886a0415020041014082bb435420879066c818a43ad20d69009887e04399a1e310598830a439da07030cc080e041e220a5b0d80801dc0fc20581022682604192a07bd05d181e6200ef02010d8083a043eda07150538803943eca079905b68260400ee0a0d057480004159600a90052866a4027e07bd06278006436a202528381c1c0436020e8105c483604009207030615808041d0207990076831ec10cd0703838181e040e6e0c7b83cc82db41972044d00e7c2e8c0f79080b83808202c006e1f990dac8089410b21acd0f7482c840d12022f05ef80a6c1c3e01cf06f08178412b20c7b056181c0411d61fad042482a9c10fa02cd025283fc407060c93034a81544083e1e8d00c48210c09a6021f0fc440e0e04021b01074086e841dba058102778134c04da0a81022081a540aa20383000086aa41e9a09810278869443d021e19002080a04006a09910798826841dda0d2b078080f0432c20b610254827540a2e0621056f804fa18f7049106c0831ec0e021b010740814c414ae19c107c0806340ca60a8907f88129400ee04f1053a8183c154f0849043e82e8c05990a57852b87fb43f5a056d0424821f4059a0ba3025283fc4154e04d30540811040d2a055101a887a34086201c904f787942154f02010740814c415d20aa1000081a541e9a044104208070409e20a81002080a0403921c81009887e043c621a810f4681e0418621f89013e870c41e020aa70518814d40b2d06db836d81afe045e08a3827a817ca0db70de102f083d04394a06db059081a2417be029b070f8112c114602470380814c4102206bf03ac86d640f9a0c4d0f748016c171204690523832bc19560a8d0efc803a41502074d0da68328c087600528523c7eb409d20849052387ef4349a0ba303a680ccc1fe20441042082a0400820cd9065187e041a860231055080c6a08770b810fde80a8417461a4c802dc11a400b604e9042487ef4349a0ba303a680ccc3a82043b04bf41afe1d0206bf04f586b343f320959050081c0413ce0b8902488360412961b01029887eb40ada04e90424821f4059a0ba3025283fc40136072b06a082a04108201c10d5080bb410f20cd90eb4835a402620041014082f4c04d21e310d40801e40f8e035104c0830c401521c310052828c418d21ec5053e4279e0e020abf02748212410fa02cd05d1812941fe2009b03958350433020a8100e0809b4070209e701408160435021f8884f5c27ac15761f150661803040092053f0740813a41092083b003e819341e020ba3059683fc406661f9500d34330e0e020cc305c4836041d0202130d6c8018c3e8202db0010826c414be04e90424800bc00fa064d019682e8c0fe201c9022b813c409b2013e8031c6c0409120ac1054080a041c8202dd0d5086a0400c61f890274873743b6a0cb6855dc3a040a620469055d826d4012a086d0036832cc0092) (ReplayFast.packedGroup 6 0x579049d8269e134e0287079282f5c0c75028785eb80a1a134f04eb079282f5c175209a70694826bc171e0c8e84cfc34a417ad04eb810080e54164204eb07a08749417ae0ba90d9081c9417d60d2105048391407821e010e78830043b4a02f5007882a4434aa1fa904cf80004185a02e5048340efe1a9209490de0829241a020b2101df81c1a06bf022101af82d8401a2005101e0839843c020311051a86f240ccd035f811080f2c06be0dd9026c8063c0b921be104e48101c013202bf06734063e0562018f004b40d7e06be062104c580c4434c203c10730812a415e21d9103f540efe11e200f101e08780416c203cb054b42fce17e6000083f5c088409e2035f0f0c81faa012f0097012a40e7e073e00a501df80f2a0ccf0667045f827220eb70cc103ad42f5e3602053103ef87234063a1d1d068e87bd41bea051d006a81fe41ab2098d048e86814023a0d7d05eb815540af90b53801b82d620d87070103508320415020281072086a0437020b8101c081b0a17af0bd707e881a2401460da102d0829840c3a0b61002882d6407821e010fe886ac41c0203ff05a981a4404c207ca85a9c6c240f96076905a9817843eb21b89033f41f2e143a093303e58331a17af0bd7030e833bc361206d306a3838bc146600d906f0817841e821ca50fac82d64371200bb0353837fc174e021d0234819fc084d00bb850e81da43dd200bb0dc080e0408d203868677c1a440da60d4705ef838bc1c3e04b7014d828cc0bc20f410e5282d6419de06bb050080804044206a706ff8364c18fe04f105818382c0af907df8100808840fbe0c27005087c84191a197d0246802343e1a01b9040086c34080a1c1d0ffc81de4161a090106d382c840d120a110413837843982092d0d8480e7c3e4a0b4f024280294356203c105b082dcc124d0827841382adc3e49082780f8837c4045d0ab7823882d3c090a1b09011742d3e03d20b4f0efc803a4183a1d0d0d8482adc125a1cc1041342d3e169e026103898230436120a270493c3074038605e104934289e16e6088505138234412a2064501e08398439e21c01060086b241eca08e10d308314435c20e4502ab81d1408620c6f0d5c8001c0aa2015285a7c2d8401a2005101068248407820e610f00873c43a420d210188865440e6a1ab10668838041d9a1d4d019082d3c110a1b09005242d3e169e074506378001c109201db049680984110e05510d84810c435710b4f8389823040aae0c1d049381784361202f88493c249c1a19055782ab8006437790c27810080884184e1b4905a480d241a92094900a487924378206490d248292404921c49068081acc16420689050882d3c13e208af036d82e8439820b82836dc1b6c11820d610f74807bc3bf200e90750822840f26024f04688191407821cf10e00823841c8a036680f7c6c24038601ef05b080344124203c10730874841a420cd101908249c1d42036781b38155a03df01ef0468825440be2064501e0839843c021cf10e008238418a200f1072281c1c3c5a034f05068092c0862085700308180401ee0849043d83a82069f026101a78135a0db705e105c1427de13ee06208613c0884184e0a01036d807541f821a2d0f6a822e4017206d50d6a82b54060a1d050716818b40a020b2103448398c129f0a110d848253c32b21cc104a1816ec074e06ae84a7c08841962094f00b5808840d1e09c902548026437920dc901e0839843c021d210fe8813441a4208f10d588148411a20cd10d38808d4386a1dc905a8879440862074501e98729412f20ebd01d941a3e38b2068f02ac83b1403d207ff0e6a87a9416a208d102f88191407821e010e78812a415220cf50722821ac17de0d890510800641d7907ff8ff0811a40ffe1b25057580f7c17df047105f782bae08d20aeb03e483af215d70aeb01e080f6435921da504ea8282c0d2e02010d8080e94108a1da504ea81e9c39aa0a0b0d5481a6402b204950539817943f5a0ebd033383694396202e504d08316c3f1205810013826040e2a1a5104ef83cc218b71b01029881a0415020e410d50804c418b60af68539c6c040a620a73069d81c0404021b01075e8199c1b4a1cb10172826840306068102d8807b415ee0a81002080d040c621a8d003a80054354206410098878c416621eed04c081604067e0c22836dc2804044206db0782819e40e0a0f25059081a24149e0d21072280f0439e21da502548191436120b510f2881ae4139209690e1683694357906db8500808040db60fed009c831540fda19f5007a83414100a0ef5037a825d415720237059081a2414220b8306f08178439821ca50d7a8296406ee1c8500f881214110a00cd0f16809641c5e026f06c48160c113e0261023481c8c00920cf7055f83fc41092050d05de82bd43d4a001907d081fc41bbd0583835c8794411a2095101e0839840dc201cd0d70877640b060396844fc0884113e09c9025480f041a4208d105498288206ef1b0905ef809bc096e03768673c3f240cea1f3c81bbc088406ee0ce70110819ac044205ff039d8088402f20a6b0cfc819cc3c0219cd0649417fe1316062102ff8366c1a2a0b51046880f043b4a0c93833382ef206ef02590f748098408d207230024833dc06ee0abf0e2882a241fe20849001381434177a0af5064980fac12ee1cf4836dc2804040206db05fa823e401f202b50fba83014000a0739071182c840d121b09025b8050c3e7208530e428221404c2089a8549c6be416a1089b80e18226a0db7097b036d837c412660a93001b8103a15270a010100828441526022f05ef80a6c1c5e0e1f02f087304096e0757061b808040002077b06ff81a9c1b260c7f0278823cc095203c104cb423ce14020221047982724097e19a900528242c0802076506f98265e343a0bb90705825f2152705550590825f20db71b09036d87304152601c2836dc1b6c03d2099704058284415360aff0703808bc08960bdf014d8387c00ea001d0474817943dd202290514810bc1bc205e1015280134045a024d0626823fc3542)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x361072286cc435320a210dbe809520a6f020106008081407820e6103f48234417a21b710fd48142c0a6e01a4810bc08043602060701d1811a41302077d05748085c00021f9507a6828543fea04f100c8831a43f5207e90fb88695407821e010e7880f6406c20e450d4c8388414421b7d00df4369e1b4e057b010086c041616039502bb81c8411860e410e048060418760de7011b824ec0d66014703ef8171a16170b0b06f3808dc127606b30445800dc0449088b834482e5c111609cf0fcc87ba40f7609f706cf839043812018105408010405020bb10f2a87a0407aa1b09070f821cc1c560e2105108728414021b0103038203c094a03a304c082ba40a3e195d043e8091c0cea1db902788313c14ea0a4b055781004395202cc84e1c1f94100a000507328092415aa1ff904e1834a43642196d0231808b202ff0607049481e5c0a520e41054081a0402fd034b8edc819d4069502af842480d7e15ea035f05de4051e1e8201468123c3d3410f909f78478803c407821e010e0082d84141203cb04fb4367e35620a9101e08780438020b610504827da0a3f020100008147c18020e0101e0878041a4201010028827da12771d2507a0824ea00e70bc901e4807c400e61f2505f5c1d4c1b4d0073803986f04149209f1035981d4e36420bd68039c2acc044202b90e5c829e43a720073060080f0411a20bd703a942ace04020bd705d482acc36420721011b8379c00020c0101e08348417d6001306cf42ace0d560ab284fbc2ea414420e2104fb821f21b6701d5007a87dd411aa06490d86818141b6601f10d4880134048e02ae86d9c257c055e0db305eb80f3a13ef0a010edc819d413ed05f7838083a0412ca078d0dc682e3413ea1f8d01fa83e341c921dd501c68117410ba05f70d8e82d6c190e0d2685adc13a411d20a8d05ad872941bc205e10e60816341b1a00b30691876340d120afb0712877e400ba0ba30ebe417de072a0c870508817dc0ed21ba506e7838943f3a098704998345a0bef1b0102fb86e24110206a1064082a0405021aa10d40810bc0cae0b5b8d848261a190f003705ec4257e0aaa0b210ebe82df4145d06bf801b80272145f0bd705d48110a055f085907a080aba01c7003701ac42dde16ee036a849dc66e43c92093a8563c6c04072a0ac703ce82f5a158f1b01029882f5c1ff20b9d0f4e80e7403ea1df50f32875640e1a1d9d06ce81674158e05e10e6083d04394a0f59032c80d64371200e3016bc155406f900e38408800440c0e00e3016b82b04145e0281014d82a5408aa0df10f64832743dd20ec88071c204400220607007142b1e361208a38451814aa0be70a0102f987c140bea0325056382c840d7d0ac7856381afe133e0ab882f9c08040be60395059080abc045e06bf04af408be0c0e0ed5005c81b541ab20ad505ff417ce0be60ed5005c835640fbe050082f9c17cc11461975039c8267c1a4905f382f9865d40a5505f38500808040be6022f0643417ce0e7206be80a3c2844134506ab80f886a4404b2004d0392827c43e4a0e2500094268e1346075103558051c0be602a5028083c940e720ab9068082d6a028f09650eea800da0d570b2103558051c1402094f0782819e40e0a19b9026a826e43c92088e84d1c06e4100209a300e187c920be7075102f986f040d6505f38500817cc010a1f05001b417ce0c0e093b001b807541daa00b9036a8356415aa05f306894110e08860a1107a080fec0856096504fa80fd41c921dd5078687814363a08a3073740fee1ff201f50efa879943ab2070d070287274114603fa8215c10ac0e42011f05c7868141c7d0b8f871f872343dea0df5006a81fe41ab20b8f050e4047e0bea1975026a815241daa088d0482814543de208a285c7c7bc4171d0e3f8110830ec1b4e0e3f011b8379c023e06b3049d81f7a1b4f1c1d06d3410ae0a020f25039c82ae4120203b9068081d440d7d044384be834a410f906078740814c41a6a1b6505b281b14358a0ac5016280674342a0d0501b2830143aca1f550d2486b54080a1be50e62833140c0e0de102f0873041e820443039486ca416520dd50590810ac1a5208288303c181c16421a910451820a417ae0d828303c004c006e0b2905eb814ac0c0d01c38f788070a111f066502bc8269a1a270d1304478004c17fd088f87a08267c17810d13868982f5c111d0013850087214179203c900f8819dc1daa00b90eac80c143a0a1b2505eb8004a0cef06770711877d407fe0c0107008772407821e010e908148400a20dc901e5823dc06f90e23871180ffc18020e010ee480f043c021d2106908148400a20dc901e58130411ee089305d482df417ad0e238cba87ce417ae1b210711419de0cee0bf50cba877d41bea0c05000281ce43e720769053781fca0cef03ff0600838043b9203c10f00874840a42005106e4819dc006e04c304b782f5c014608f705be4130e0a2a09bf05eb40abe03aa198d0fba821341e3a098d0157807c407fe0c0107008772407821e010e908148400a20dc9026180f2c11ee03bc8157c14ac055e09b70f7882e4c009a0ba90267436ce048e004c84dbc7ca4009a08590123c6c84048d02af81ba80abc08e20751042c83ce4048d0a2f8517826dc1b66037d0fec812740baf05d704ce408be17ae022f002c82164121d022f879c808bc08d6032e8117c11ac0a290987838083a040f1a1b8d0fc683e340e3a038d04c3808bc006e0bd90dc4811ac1c4a07690f74822040d420c8105a082a04050203410d5086a043a8200470460836441b1a02cf02c681bbc0c86075b01fb875f2130f0ba904c3800dc0bed0b8f835f82e3c065d090f859486b34121d032f850e81f7a171f0b8f03ea8070a121f0b5905ff4253e0e8201c285ffc28040fbe06bf07e0868b4060a1d050716818b40a020b2105ff82f040d12094f048782ea4065e022105c782e2a0fbf039502f981f7c0b66052b80e1814aa0b6705b3067f8191a0be70555027a81f7c0be60256849dc28040b7209650782819e40e0a04d504dc879940cca) (ReplayFast.packedGroup 6 0xe410ea08169c0666099d01f587f6216ef0beb07fc807d43bea1e650eac81c341c0a0b7681edc0f6c13771f2905f583fe403ea1df50f32875640e1a0e0504dd80f2c17d60d4e81edc2fac0d3a1a9d038e83c74193a1ee901ed81bea0c47060705f581a74353a1e65038e875641e3a0e05014e80e5437120d29056381a440c460fd1037f832743dd206cb00518127406fa0b61011f81b0a0dff0beb037f4188e0c0e0beb07fc879940e3a1d59078e81c341c0a029d0311811c41c3e011b0f808720415020e2f03d683024333a1b01029882fac05a50e1f838086c040a62060705f583fe4173a003900fa81a743bea1a9d0f3281c743ab20f1d038683814053a0e1f024e8182c0fc20543035b836c41cb21f11065080e0404861981072082a041b1e1dc50fec838bc1bfd0e1f85f583fe43cca1d590386838141c3e029b071782f7c06fa020105f583fe403ea1df50f32875640e1a0e050705813c41e9a0dc300004382e17d60ff900fa877d43cca1d590386838143c320dff070541b0e0c0e0beb034e86a740e3a0f1d014e81b0c07b60a8107208720414360b7f02eb87f620c470beb031140f6e3602053104088004417d603da84afc2fac1ff201f50efa879940e3a1d59078e81c341c0a0b0685f5c2fac12ca09f501fa839243baa0f0d0f028257c12f605f685f5c1c0436020beb07ce817d4160203010f2e8397432ea04d502a483b54111a0905044e8197412be01e9035f82ea41036009d07a08004c172e09a304e941afe160e06bf05088304a160f1c8500f882c1c0ced0c138609811c41be205f307178100c1bc205e10e6081ccc3e3a1b89072c81a0435020a810140872041902060704814304e0a620011028a87ba418260fd101f1837840bc21cc10fc483a7404ba068102d882a04008206290e40830a435d2058f07408181c02e50c1383038304c3e3a1b8903b48005c0d0205b10d408006c150200410140818a439020c290640871840a560e8103038180a17d70beb0426826341b650beb811082fac3fca0fe5015c8659438420c21053c874e4020a1a050517807a419f601f101ff8281418020e0101e08780402020bd703c7433ee19f61ee506d386b943982047305eb82dea19f705e10239833ec164a099f05df428be0aaa0b210d48828ba17d70beb04af81aac1bc205e10e6083d04394a022f04e18051c00ce049706fa830bc1439006780a48019a092f049705fa80ab4185f01f106174125e092e0c2f00f88223a138719f50f7a86bd413860a588617c2f5c17520c2f028e83564143a042f030d430be185e06d50cac801cc0ab10c2f86178118c055a088e8617c30bc0b9e042f8694810ba185f1e6d00b6825b41385022f80b280354045d006783fc8358413860ba0824bc02d41b4e1f348447c093413860c4c8217c2d64085d01478e4687c341a1a09c3049641aae0d56014704478125c091a008d04008108400ce1f2504cf830ba092f020101108125c361205f28447c28040b720f05033c81c14337209b90f24806e4111d0beb823882fac17ea19f500b2805240daa1f0d04af8177c1e820753002c4177e00260bd704518177a17d70bd705d482fac0aaa0b210d488110a17d70a0105f5816e41e0a06790382866e413721e4900dc803540cca057901178269c179203c90559408be0bc21cc10e5283d541b4e19d485f5c2fac11721bc1040083564045e05e10e60872940ab20da70cac408be0026022f0431414ae3612052a85f5c07a417d61b21039081acc046e0de7001b82d4c044a0689064d837840bc21cc10217c256400e61b58864dc004c1935095f8d488257a1b4f1fe103d08270e19620073803982f5c175209c306d3828441a521b21049481e5c0a520e410e04806043b2a0be10540801040502034101f081a04376201a905d88302409121c2907fe8795408120f150f4080f540c4a0479020687784085e03bf05ff87c9404b21b2503fd42ffe0402022106f882ffc01421f21024680234037208010e0e80e7c12010bff850082ffc096e0085053c80aba17ff08b905ff40abe140202010303812dc02720c5503f682ae4055e06890439838ac1c421ca100bf80d7a077f1e4904f8837c4077d07fb8d84812de14020221025b83f9405721cb90e9c80ee4140a04b90344823440c8a012501e0873c43a421c010722878940ff504b78303812dc1b0e072504df81a2410e60e2b0710828843942034b0424805fe0fc2017f01b881c5a0697044d0e5480d2c0f7904b7850083094096e07da86c3c361c1e4a04b7070f812fc08050d8785008361c1e0a06790382813aa17ff0a01030383f040f821a2d0f6a802e437820b050182874140c5a05010d9281a241be20bff04c7809a405aa07fd029b81db439aa0ebd010080d5400320a2106908291407820e61060082e6c35c21c7905f9414de360202210303814dc109207e1044b80dc432ba1cb10ec08142c01ae0db104c080f0438b21ca10574865e4095209c9071082d2c068e01b70722414de360207b5029b86ff417fa03fd0efe837f40bfa19fd075e827f403fa1efd077e868f40dfa1afd057e8020c174a03a304c08009c15d204c9028580f0432f203b70fb8878943c021d21054880494068e051681dbc14c40c0e1b710fd481544032203b70e18828c43d8a0dda8285c1fa41a4208d10db8838840a1605510e508030a0a2f022102548145c139200a503e4802a4186200c502a886cc436e204b3012a4020e39aa0639017e8006439fa0a21067e8348409fa03c1047e83d940e8a00fc829bc14dc39aa0083075e8125406aa001905a8801ec1bc505378d808181c174a0ebd029b803c4134a1e010e9087dc4334a03a3023486dc43f5209810013815440322056701db414de360205370d5882a44033603c10f0086aa418021f7102f882604042e1b7102858132400d605510061414de04021b0107408181c0a6e02170fbe83df407460981001382ba409920c4b000083c041e9a0e95050a87fd403220c690fd4802940fd21f710d2a802a407821e010e788031407b2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbeb064e877e43fb20beb07fc807d43bea1e650eac81c341c0a0aab04ab82fac1aed095f85f5879943ab20e0504af8038c142201e905f583fe403ea069d0efa879940e3a1d59078e81c341c0a029d03118314c393a0d29056381a4411450c5385f58314a0c470beb034e86a740e3a0f1d06f08178439820f59032c8188c393a03db05d486c840f2e0c9d072082a0417621f2905f583fe403ea1df50f32875640e1a0e0501b582fac03ea1df50f3287564152e1e01007880d843602053105f58354a07b703db07e8826ec17d60c9d0f7486c2404c2060705f580c2a07b70beb01ed817941092049d01be82ddc193a0261030382fac0d3a1a9d0f3281c743ab20f1d070280a74073604890f6082a040682) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e65038e875641e3a070d07028257c160e0beb07fc807d43bea1e650eac81c341c0a00e30508826ec393a076907cc832743fb20df107178228c12660e4284ddc1a241376) (ReplayFast.packedGroup 0 0x5f5c2fac05ae0beb07fc807d43bea)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x10000000090000200008000000200010202040a006000020100000000000000, 0x10000000090000200004000000200010202040a006000020100000000000000, 0x4000000000000000000000000]
private def outputSlots : List Nat := [731, 1525, 4094]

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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 49) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b49


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
