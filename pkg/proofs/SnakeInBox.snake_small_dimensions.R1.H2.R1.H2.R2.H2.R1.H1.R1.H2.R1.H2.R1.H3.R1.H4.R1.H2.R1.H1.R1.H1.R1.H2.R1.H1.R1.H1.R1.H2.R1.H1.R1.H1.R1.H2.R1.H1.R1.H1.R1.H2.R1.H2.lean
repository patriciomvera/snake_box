import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(11,true,true),(11,false,false),(13,true,false),(21,true,true),(12,true,true),(21,false,false),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(11,false,false),(13,true,false),(21,true,true),(12,true,true),(21,false,false),(31,false,true),(31,true,true),(43,true,false),(55,true,true),(47,true,true),(52,true,false),(41,true,true),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926082057) (.fork (leaf 79791760605864921497911300) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (leaf 112710479093893) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 120294539230241169366663302))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992845))) (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 97316510998665)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 1220629) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 13745439023113) (leaf 31337759301653))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 154))) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 6107160603))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))))) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 105014032031895) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910161))) (.fork (leaf 106113677893777) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 57727112241161) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 97318121824393) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 1433647)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424767508503) (.fork (leaf 34638307680279) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))))) (.fork (.fork (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983))) (.fork (leaf 135801968418967) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992909299906) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 119310502125705))) (.fork (leaf 119310502109321) (.fork (leaf 119311039013001) (leaf 128107668906121)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 130305886871693) (leaf 130305886822541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629901) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330891))) (.fork (leaf 61028197556239) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (leaf 113813078204559) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192783)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144))) (.fork (leaf 140244250521373594172850320) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007239381))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510599237781) (leaf 141453323896928613806145684)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487)))) (.fork (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 122610110881943) (.fork (leaf 135804250415255) (leaf 142057860602720521998090390))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 142662397308512430324252824))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 68725987057741) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 130307497681061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 141303956300009)) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768237) (.fork (leaf 141304224768221) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4260103) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4325663) (.fork (leaf 4342047) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4358455) (.fork (leaf 4260159) (leaf 4292927))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4342103)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759))) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4456839))) (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4538781)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4522421) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4506059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4440531) (.fork (leaf 4522451) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4538839) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4506085) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4506087) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4555261) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 15771762704))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))) (.fork (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))))) (.fork (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (leaf 1925211) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 1925235) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 37984780302)))) (.fork (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346))) (.fork (leaf 39193231434) (.fork (leaf 40133034092) (leaf 40267268206))))) (.fork (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061))) (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5145195)))) (.fork (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669))) (.fork (leaf 5309055) (.fork (leaf 5374599) (leaf 5390985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44297167421) (leaf 44834103871)) (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 45639508545)))) (.fork (.fork (leaf 5571231) (.fork (leaf 5653161) (leaf 5735091))) (.fork (leaf 5817021) (.fork (leaf 48458424905) (leaf 5997267))))) (.fork (.fork (.fork (leaf 6079197) (.fork (leaf 6161127) (leaf 6243057))) (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 53290852951)))) (.fork (.fork (leaf 6513241) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 42334217674757) (leaf 43432789794823)))))) (.fork (.fork (.fork (.fork (leaf 9346855575561) (leaf 83417800140907063963435012)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 55528088969221)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 57728185999399) (leaf 57728185999397))) (.fork (leaf 59926403964965) (.fork (leaf 61026049810471) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 35737953558569))) (.fork (leaf 35737953542185) (.fork (leaf 55530505183301) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 43435608825863) (leaf 47834057990151))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 100948774286038799349235726) (leaf 64327672045651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 102762974726246480931749908)) (.fork (leaf 65426781003847) (.fork (leaf 65427317907527) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 65427854876743))) (.fork (leaf 66528440393833) (.fork (leaf 66528440295481) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4325659) (.fork (leaf 4309291) (leaf 4309323)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4309347) (leaf 4325757))) (.fork (leaf 4473267) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 942115))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scIncC 5 2 (by decide)), (sz.scIncC 6 1 (by decide))⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scIncC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 19 (by decide)), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x33c1d3d069e814f064f4127b009e0f1e838f40c78347b828f008f4387a0c3c043d041ec00783fba0fdd03ee0deef05ee01ee877741bb80bba19dd8277007743dba0edc06ddc35b815ba02dd0e6e066e8137608dc00dd0fae83d701d77c36b816ba035d0eae06ae81576195c095d00ae879703977032e0d2e8297404b838ba0c5d81170217400ba1f9c0f9de079c1b9d05ce80e7076741b3b02ce0cce8267403383d3b83a701a74353a0a9c029d0e4ec1938093a089d004e0f8efc1e380e3a1b1d058e018e874760d1c051d0c8e8247004770f0e070e818743438143a021d870703074083a081c001de1fec0fed03f686fb02fb407db0ef606f6817b433d813db807b07bb41dda06ec1aed0576c05d839da0ced02760476f803b07db41eda076c1b6d05b6c06d83ada0d6d02b60cb6e096c016d0f36839b019b434db05360136871b418d808dbc10d800da1fad07d603d686eb60bac03ad0ed6836b016b70cd604d6806b43d581d5b03560d5682ab40558395bf832b012b4115a00ac1f2d0796c0e58365a0b2d01960e96e0d2c052d0c96824b004b43c5b07160316868b41458045bc3858185a042d0416001687f360fcc07cd0de682f300f370ee606e6817343398139a01cd87b303b340d9a1acc0acdf01660e66833340998119a00cd87d303d340e9a1b4c0b4dc06983a9a0d4d02a60ca682536014c1e4d0726819306937829300934389a0c4c044d0426c00983f1a0f8d03c60dc6e0b8c038d0ec6836301634331b04c600c687a341d180d1bf0d46054680a343918191a048d8223002343e1a0f0c070dc3618161a030d0e86068681436190c090d0086878303837818306834141a020c1c0d0606c0818101a000d0ffa07fae07f41bf505fa80fd077d41beb02fa0cfa827d403e83debe0ef406f50d7a82bd00bd439eb067a027a823d401e83eeb83dd01dd436ea0b7403750ebac1ae80aea197504ba00baf0f3a073a819d434e814ea0275871d031d408ea08740075c3f681f6a07b50dda05dac07683b6a0db502da0cdaff04da00da87ad41d680d6a1ab582ad00ad4396a0cb404b5c1168016a1f35079a039a86cd60b3403350e9a834d014d7864d024d4026a1e340e35031ac3468146a02350e1a061ae04340835001a87f503f540fab0dea05ea80f543ba81babe05d419d504ea807507b541dab036a0d6a82b5405a839ab83350135411aa00d41f5507aac0ea836aa0b5501aa0eaaf06aa02aa8655412a802aa1e5583950195434aa0a540255c38a818aa0455042a002a87e560f9407950dca82e500e57e1d940d9502ca866502654032b0f4a074a81a543528152b80a507254192a04940895004ac3e281e2a07150d8a058af018a0e8a834540a28322a09158045078541c2a06141a15c1428042a1c15060a020a8205600141fe507f281f906f97c17c807ca1de506f202f28679609e401e50f7283b901b970d72057280b9439c819ca04e58239003943eca0f640765e1b640b6501b28759035940acb0cb204b2805943cc81ccb81990699414ca02641c6583190119410ca00641fa5fc1f480f4a1ba505d201d2876960da405a50cd28269006970f52075281a943548154a02a5872903294094a08a400a5e1f240f25039286c902c94064b0e920692814943248124b8049078941c4a06241a250512c0448384a0c2502120412f800907f141f8a07c41bc505e2c07883b8a0dc502e20ce2e09c401c50f6283b101b14358b05620162873141988098bc1188018a1f4507a203a286d160b4403450ea28351015170ca204a2805143c881c8b03220d22829140488388bf062202228211400883f0a0f8581e106e14170a03841d85c1b080b0a198504c200c287a160e8406850d4282a100a17872103214090a088400850f82c1e080e0a1b0505820182e1d040d050282864102414020b0f020702818143408140be02041c050602810102014000b0ffc07fc81fe437f017f380fe077e41bf205f819f904fcc03f03df20ef9037c0d7cf057c017c873e419f009f208f9803e07de41ef207781b79c16f006f21d7906bc02bcc32f012f201790f3c073cff819e069e414f202781c79063cc08f010f200790fdc07dce07b81bb905dc80ee076e41b7302dc0cdc826e403703d73c1d700d721ab9055c015c872e60cb804b9045c802e07ce7079c039c86ce4167006721d39834e014e4327209380139f0f1c071c818e4347014720239870e030e4087208380039c3fb01fb207d90dec05ec80f661dd80dd902ec867602767807607b641db206d81ad9056cc05b039b20cd9026c046ce00d81f5907ac81d606d6416b301ac0eac835640ab032b3f04ac00ac879641cb00cb21a5982960096438b20c580459c10b000b21f9907cc03cc86e660b9803990ecc83660166786660266403321e980e99034cc3530153202990e4c064ce04980899004c87c603c640e330d8c058c80c643a301a33e05181919048c8046078641c33030c0d0c8286404303833830601064103200181fe907f4c0fd037d20be901f40ef4f06f402f4867a413d003d21ee983ba01ba435d20ae802e9c39d019d204e904740074c3ed01ed207690db405b4fe03681d6906b4815a065a412d300b40f34839a40cd034d3829a009a438d20c6804690434c00d03f520fa903d40dd4f05d401d4876a41b500b5219a9826a006a43d520ea806a9c3550155202a90e540654812a608a800a90f9483ca01ca7c3650165203290e940694814a6192809290094878a038a703140d14828a4045038520c29810a020a400521fc80fc9e07c81bc905e480f2077241b9302e40ce48272403903d9383b201b2435920ac802c90e64c1990099208c900640fa4fc1e900e921b4905a401a4875260d4805490ca48252005270f24072481924349014920249871203124089208480049e1f880f8903c486e202e2407130ec406c48162433101313806207a241d1206881a890544c051039120c8902440444f802207c241e1207081b090584c06103a120d0902840c84e090801090f048382018243413050401048702418100813c101000121ff107f803f886fc60bf003f10ef8837c017c70cf804f8807c43de01de303780d7882bc405e039e3fc19e009e208f100780fb883dc607701b7105b880dc075c706b802b8865c412e002e21e71839c019c434e20a700271e1c700c710238821c001c43f6307d803d886ec417600763876c036c40b6219b009b100d8c3d601d6206b10d580558f80ac072c4196204b008b10058c3e601e6207310d980598e03301d310698814c064c4126300980f18838c40c603463c146004621c3106180218820c600301fd107e881f406f4705e801e8877441ba00ba219d18274007443da20ed006d1f86b402b4405a21cd00cd10268c11a001a21f5107a803a8e1b500b5101a88754035440aa30ca804a8805443ca01ca3c0ca034a20a5101280e288314604500851002887e403e4703c80dc882e4407203b220d91816406644132201901e91f0748034886a44152005221c91832401244112200901f11c1e200e221b1105880188874460d1005110c888244004478784038440c221a100a110108c38201822041104080008e1fe00fe103f086f802f8603e01de106f0817806787f04f000f087b841dc00dc21ae182b800b8439c20ce004e1c11c001c21f6107b003b086d860b6003610eb083580158786580258402c21e600e610330c34c014c202610e300630e04600861003087e803e840f430dd005d080e843b401b43e05a019a104d0806807a841d4303500d5082a8405403943832801284114200a01f210790c0e4036420b2101900e90f0690029086484124002421e2183880188434420a200221c38401842042104100010c3f801f8207c10de005e0fc07803b820dc102e00ce08270601c01ec1076081b006b0705600160873041980098208c1803007d041e8207401b41e0b4003410ea0835001504328304a000a0879041c800c8386900290404821c400c410220c108000821f8107c003c0f86e002e0407021d800d8102c0c3300130201810f400740e06801a81054080a007204190302400440802043e001e03c0e0036020b0101800e80834060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b052d8796c3c760a7b04bd85c1c118e0bc705538321c2b8e17db04038b1a45ad23fe8980cc590411220a489ff4c30a42bda1ded0eac8a3a412ca16cb0ae58772c116615b305d9879ac2fd6166b0e8e827b43dba09dd055685674170608fd0afe87dbc191a0a951f40832d412e928e9868482e143f0a164504d7824bc3fde0ca5139882f941672082512604b5a62bda0b9d042e830a43ab209d905c582acc3d961deb04b282e0c170a17fd04d7832942e712c698af6877b42d9e36a90ece82e743d7a085d0ace87fbc185223a915d4c2acc67530b8b04ec48ea63d961deb04b282e0c170a17fd0f01826bc19de166304aa87cf26d532f29045985b2c19d61ded0614825943f0a1645049787fbc3f7a30a98f6e88ca43cd2159c9794c57b42f161e6b0e8e8277417ba1e389194c57b43bda0ceb0af587ef43dba09dd0ace82e0c184608fd0afe85b74152a1f6e9514c20042bda0b6f0686830a43d7231890b678b324117a0abd04de874743cd6096b045982acc2ce61d8b0b65828ac2ae61f0b0fc582594170a3cc90f2c87eec3cb617db1e08877a43e420a0110884f3262ed227d09664cd12412ca0b850400857b474922b1118a4822cc145615eb0bc18300c3a3a3d5104b582acc3e161de9053087c842ba931498400857b43cd633910e8e8a68445213a498b7e87e0c45c215eb0434822cc672134498400857b42d9609cb0ae5822cc3d6615b30f99879ac3c5617eb0bc187e0c18061d1d052e8775473130a6105b0876026313333113d8820042bda1ded19f8821643cb216a90bae88b842dfa15fd1704825942d961ecb04e58572c11660ab30f59856cc3cd61e7305c5878ac2fd61d1d0f6c85e0c3fba1f1104a08f826118209d49704c30043bda1f850b22824bc3fde1669063e85674198e0ac70f638296c3cb60b5b0abd859ec3ab61d590b208754458e133f18600834241906176d05dd87eec10b61e5b0fcd878ec14f6097b055385f6c100e15870eac8b1c4464208d10ba88c7442c820a490f2089d443a620a8d055a8c5c412ca0b850fc285914135e092f0ff783294104a2971939882f9262e315ed0b6587b2c11660ab30f35879cc17161d1d0f8885bf43bb12c71859c87ce4194a17fd04d785e0c170a17eb04b2856cc2b9527b18684857b4117a0abd04de876f43cb21d1d0ff782eec3f761e6b042d8796c11661e3b053d82a9c100e16cb04b282e143f0a09af0497832944e620be50412875645e630a490ba889d824e631e130b9982ccc3ca53331840085da42fd209af05c2825942d961ecb04e5822cc15661eb30f9985d2c17161ef3060285dc43b020b610484833042e821ed89418c9204158d303185598246a4063085b0eed4ff46718217e90478826ba4fa308010b1c8e9843c7216510e908308415060a0104ea85454442131d184c88234419de080305ca85e0c2bd61deb05f5822cc15661eb3049587cac17161e2b0b7a87b542e6a16b50f5a877624ea30b1106488be445cc133518af587e0a46a30ab305c54f5462bda21510e8e87e2c1566096a94a8c59a43cd2285090a8c57b46ac23a610e8e820043cd6096b045982acc145615730fc58df8248a31e5b05634e1462d5a09ec9428c590460a3159d1028c756c16b61ec697c8c7dbc3bd615fd055982e2c3bb133918400857b43e661e6b0ec08ca443a3a16fd0fc188b8417d6155d0f59878ac3daa1e210eea4ca462bd235609148c57b46ac20c03051e85e0c3daa0beb0f59878aa412308b30f354fc462d8609e304bc8246c15661d4a9588c57b43b160b8b045982acc3cd61deb0e8e85e0c107a35609088c2004782216210a90827542a7215150541888463e221dd89e08c58e43c7209910541828c416221dd89808c7b6413b215fd0f884bf86150609d89bf0c83842c7127e18400857b43dba08190e8e85b3c3cd6096b045982acc2ce61d8b0ab987e2c3db216391d3087c44140216509970c216c177522e184ec87e0c59c30b8b1a70c2acc3bd524e18fc18317413c528e18ba5822cc2a9520e18b2887484184215d49bb0c22cc3c3527618684878ec12f60a490f5282ce27ac308b30ba54b5863a3a35618601895862f061e390af5822cc2f152161842d878ea7cc33dc10af64b98619221f6f0f5c8f10274c316b90f01878e264c320610af6489862bda09e30f718330c2d461d1c9c30c77b412fa0a7d0ace481863baa15d50b8a8de862f2a1d1c93d0c20043cd61d6b045982ecc3b160a2b0ed9877543b0229a18b60823043db121a18400857b43baa15d5165087f743b0217150e8e48a8618061d1c9e50c7c347d012ca18af687ccc3b6608b305d9828ac2bd61d6b0aea85e0c3f061fdd052e87472664322210bc148c863aa20b511f1085b3c19de178b0f01822cc424315eb0bc14f886132239c09710c5bf43a3936218b0687834121a0cef1f4087dba444315ed0eea857543a2a1fdd0e8e4e0862bda088d0646833bc3ede2ec10fd5829ac116615b30f3585fac7b8317830fc18200c15fa1d1c9ce0c754416a216cf06778780c2a712ec184468323419de1f6f043685ab419d922c1842d87e6a798315ed065e87af43a3924c18ba882922718317690bf483014135d20c18b09854b43a5a16ec9ba0c20042cae09570fab8840266831fdd0aea48d062c2608930649856226a830b9f05b78562272830d090e98854c41522155105244b9062a6215350bed8796c120d2a418ef6859f410fa159c9e20c24342bfa1f829a20c3234152a1d349c20c79f418fa159c9820c77b43f361d5b042d82d6c17761ec704ac879f42b392381860087e6c14f6097b0b20875643c321d51059c486062f2a15d49f40c30041a1215310e9882d443ea23281864882a447903164105248596c49031e5b0a9d4e2063bda1ddb0bed8216c3cb608c70fdd8256410b2093d04be856724603080104f78227c13be21009280c2004189e164f05a7884063b023e018ac48b8062d6636018f5985fca4c031ded0efc85be416ba0a790ace85dec2ab616c69200c20043e661df30ec08747c2b11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab30f598322c3f16156b0acc87a64184215a91150874e24a1b08010b098311474ea25f510ea88fd413220c610ec088c043e660cb30b5982c9411660ab30f5985b2c2bd61f8b044d825943f8a16930b018760c11b2153891fac58c47e4a0b49063088c024beb080106848208416a215550ec0820342d661e870f598216c2fe61ddb0b1882a4469eb0a49127ac2d242b1138f5861c8776251eb15ed0b0987f4447693f75860082e842fc21ee10ef087d3c2c820c2906228316c14b61dbb0abd8e9d4105e0bb9046887ce411720ca5058c4e9d6100215ed1bda876043e661db3045982ecc19161d6b0ecc856642b520ce90e8e4ded611d215990f45856cc13e6313491dac84d43aea168317b28580c122a1d1d0b49856a43d861d5c975ac2004117a1e8304c182afc197e1fff0bff82ffc3bfe15ff04ff87bfc2dfe2cd5171a82e842fc21f4f0614831144f4a1e6b0eb5822cc17660af30ed98a4d63b0231358fb887822426b09911b8a4f8d6506a0d08971ac3424406a0b510aaa820343d0e0987042d8296c3bb6093b1f408a0d62c521e290524480d618020d0910ea8fa042c521e291f92829243c76153b042d8796c110e165b0eba85a542c8121d586008776c17b6085b052d87e6c190e1641116ac5a5419221d74966ac2004180209e505dc85ee4105e1f4f13d2879ac12d6156b0eb5822cc15661eb305d98322c2d9617b30fc585fcc3a561db3197287cd43b0208bf0410823a415fe0cff047f87dfc2efe25950b20877842d2a0c910eba8321c14b60bdb0f038fc542c62093504c8856543ee208a092cac7e6c18b6085b052d8221c3b7609870e8c85cfc2afe167f063f87efc177e30950618820c43aea17d504064c2567e2a0c45138a4fc5610020c211b8acfd943a712715849f85a642d7e1ebf04df856fc3b7e17bf043f829fc12fe0b7f0f9f82d642eb209650a9f820e43fa21d3e990ac55ac442b1eb31e0ac5fcc2b112c1598d2857aa682b1f950aea490561166082f0af58c0563f0617830b7e827f453c937e5845982dcc3ba13be58468822e257cb0b730679822cc1766171b0ff58ad924bcb08550aea4e7963d5a08d294f2c57b42c260c030b018bb963a3a16930ab58eb963d66089a9572c26b413d932e584148562245cb1df30bf987fcc11661eb305d9857ac2ad60c9b15b24fd96164a158897b2c300c1006082f04688337a56cb15ed0b0987e0c2f0616fd04fe895963a3a1ffd0b494a596155a09ec98b2c7acc2d15216585e287aa44cca09649b32c780c3a7126658b658272c11661eb30f3585a2c4f4a1e989a32c278c48cb26a505f54e196116616ca9432c82442d953065845982acc13160b8b0aac87b624f4b15ed0b5e89f12574b09590b2c876e42e313da58610876025b4b15890ac8876024b4b2f050f354e69613da29a58fd58c696116621a58ef9856227d4b1fab1a02829aa6d4b08250ea449a963d66151a9d52c5fac2b660a6a9952c7acc18d522a5853685622794b1e990b1087662694b17b904ac492961166178b0e9c4a2963a6a085b0b034829650622a409f92c300465020d089b92c784c4e620a13060982f0c464b0c630f294f496100215ed0b7482ba43a3a1d811892c75ac424b0bb30ed94f8963c661f029712c796c3d4e27309312c77b43ab63c2505ad87b1c2b393c258f0987e6c2cb63459042d8796c18c60b270f538794c17860a1293e2c56f43a393bc58f4c87b64678b2351054548f161a121e130bb68552414921e710bd682a94184a0ad305f24bb16116615ea9b62c5e0c3f062e2104018300c19de16cf1662c2234698b08d10a984931610020c2904b285b2c139608b30f5987ccc2d16159915a2c31843ac21d8091a2c7ae4408a3a450fc2824bc6e7216a91922879a410b61ddb1b108e9e453713a458ef682c745f3132458fcd8be64180209690f3485904125e0c190ec2826ba408b0c010ef68c5e43fde30051fdc8c4142d5237050eed85f6c10b61e5b0fcd8231c154e09070f93856744e620969066e82b742c821fe3060c856843e4609af049a828142c1a2ec10ba58bc1611661faa9b82cd884185222e104b2857f43d961f6f05598323417161d31058887b62620b388118208d88472720c8d0446830a43ede0cef04b285b2c2b9634058459856cc3cd617eb1f304c0163bda1d9d1b7c8e20412b20bbb042d87e6c118e0c291c9c8567412ca088d040c85b2c19de16cf045985e2c74c136f98600877b42d522b790eed85f6c10b61e5b0fcd8231c120e159d0b0c85cf42c8217c1049a85bf42c1a22e095bccd88474f20a1904d7830a411e209651cbcc301452f33d610b654c5e66e7216a9195c8d88450f216fd11704e9e63bda159d0f6382d6c3ab63939064687dbc15fa22e0943cca6e47e22092e903cc2acc3f153fb98400857b43dba0819050c874742d9e09af04b582acc2ae61f8b0fa58b26253731ded0f3488b842bfa1f6f13f0832342b3a20511c9c4cae618021ded0eed8216c3f3608c71f88824bc61731e690b348fce62b3a16190b204dce6710209591b1082eec10b61f9b1c108e4e25a7315cb0fc1894e62b6617ea9c9cc30042a621d310b5089d442c812e398af6830a412ca16cb04e58572c11661eb30ad9879ac2a3617eb0e8e87b8c2fba17829fecc22f43d720801178c85b3c69b21fef1e6087af43cd6096b144c822cc1566084504858762c2ae61f8b1d30858e43c72165105418280414d209d89a6cc30042bda1ded04718da645f320b1d0ece8bca411660ceb0af587ef413ba0b850fc2826bc125e0c190f348308c7102095918208d8842f76164105c18296c3d2a08fd0ae385b7268b31f9b0b2d8216c3cb60b270f538fe664e620c1297ccc30043bda0b850fc2826bc125e0c19050c85674118e1ec7042d82d6c17761d5b04ac859a42c8136998af68a264173a085d061488a6612ca2ba90f654b26674c216390602824842ca128999794822cc2d960c2904b24bc662fd209af061482e1412ca16cb045985d2c7fa12d1993988284a6a331e5905dd85eec3f76) (ReplayFast.packedGroup 6 0x15310b50879625aa7161304f687bb43d5a1e6d0b368854e2b1216930ff98d94e17660c9a9329cad1410013a538400830a45c4623a31df18f24c58263213066b85ee4494530539b00855aa40a71df31fc9cc64c2b112f9386018580c4f271d1d067e85a4a57271f330b59876cc11661eb305d9857ac11361d6b1ff64c64e14da1eec90c9c326c2d253e938b09877cc2e3626939dae85622752708010fd0825843b012293852d8781a7927080116098c84c19ae36130fd5822cc3be629130e9882f6c43aa0a5b04108321c3b020b750eb082ab43e9e2b430ac44a44e5b063e3505ba878ec5c27085b04434d84e5fda38a30443885847c6932138400879842f421d809609c584c3e6616b3045987acc3f5617f3044d827b43dda27e393ae8562277c70c950eba8221c190e085b052d878ec17b61e071d318b98c100222e3051f8d6f44cc608bd0fa787d8471c522e384008dd8c3e9e1f6105de8e38e3ac20c61066b87604177224150f994dd8e100217b90edc8335c105e1e610bd0876043e661db3045982ecc2bd61d6b1e608c0525cc708010e988c98a4cc7157d1ade4e98e10023e351931c335c3cc217a10ec087ccc2d661db3045987acc176615eb044d875ac56ca08bd1e608d6f4147d23a38ac285b943dca25a29ad1cf30456c925a384008e28c3f560c6b0535822cc3d6615b30f99879ac2e36151b0bf58888c147e0b451251cad143e9d38a384008584c5fda09ed0f768321c3d5a0a5b05ed874c419ae1e610bd087604460216b304b68a48e3d66089b0b494848e3d5a08330b494b88e49061d7505ba83254155a29c31cd24888e2c263cc10fc185e0c13c61ee30aa982f4c2d2520238400824243c121db10ab88760277870a5b0bdd4af0e3bba15dd0ae648f0e3f5608b30f3589e94747925c38f048e70e3d661ef294e1cbe0c19ae2d831ba185b945c6a0cdf0f3685bb465871fab05358b074116615b30fa7879ac2e3617eb05a28ad9479820a3e9ba1cad0c3e9e2c1d04f64ad0e2f722e350e988337c2fb621d50f368796c2dda1fbb0fd5829ac116615b30bc5879ac2e3617eb15b2822f443061e59063785da43fd215250417829446cc92f8384f68de0e10021fab0535822cc2b661f3304798cb725b07176d0f148f8d42f5a1e3b042d8751a430717db10ea8796c18321fbb0f2c4ea0e3f560a6b0459856cc3cd6171b0bf58ad9249070887064382a1c10b60a5b0f2d87e6c3c76097b0f4385d1c17b617bb046d89ff419ae3e350e9882ee42f72082f0fa78b07468063c030459879ac4f4a0c451a8e4f00e15e60c451dbe4d00e5e3a2c15180a4e00e16e60cf3045982ecc3cd6171b0ff58ffb24ffb205d16ae87d3c66fa2cfd16de85db42ba21dd104c885c4446020b910ec88337c105e080d0606879543b720b6d0f52822e259fb176d05a48c3f42ba209911e9e4c3f63ee608f30f59856cc3de60a6b1dbec782411921eec99bec5614174a08650b2282e143f0a0a3f063782abc2afa273d0edc820bc577a17910ae882dcc2ee61f730679822cc15661eb305d987ccc2f16171b05c582bac3fd639bd15b24aef65b7a15d10ee88764452792dbd98d282dca6b7b0c950616874d2737b08010600834242bda0b490bc8829247e7a16410410830643b0216590b8885aa417b216fd054187ef417ba1d389f9ec5a542cd21fb10fe049cf6180209590f2c859a4183216409e9ec7e4419be080d06068795416d9293d8b8888c02627b09650ffc821e27c7b0ba11cce8335c14522fdc9d1ec57b418d60a6b0f59856cc2d1617eb0acc876643f061783041e859743a392fdd84008300440ba2d5d0fa78278417c216410fcd8216c110e2b5d045987ccc3be6171b1a6e8bfb414d615b304798b67265bb15d10ee88564459bb17110ec04d3762c260b110ee8823cc2b1215b30535827b43dda275d8f568ed7612da169295aec2dcc3f561dd105888bfb25abb080113d28e97411661f330ef985c6c56ca1feb05d98997619e62d9c9d2ec57b416e60c8b0af5877443f0617830b7e82b643a3a083d04cc4817610021e6b0ab5875ac11661eb305d982dcc2fe61db316cec57443ba2171116d24e676180217e10f70877843e9e16410614831143f360c5b042d8296c110e157b160e8bfb418620bd11f9282d246e3a2f1d990a89e926e3b351d04598322c2bd61599180a85da43e72082e9a8ec20042bda1f330f3585c6c56ca0beb0f5985a2c3b32159904d4856a43b021ee90e8e4b0763f560a6b0459856cc3cd6171b0bf58ffb64f4a2b6497f6ca59416e937ed8b0687834121a0d0d05868337c2abe1f9f066b88e347c6a2f6d05d085f843e9e0c2906228b3b45d6a27a50f35822cc15e620ec9676cfdd413521d990f45856cc13e620ed8ed8824227edb0aad05764bdb6100215ed171a823942dca0bb90bdc820bc3e9e306d06328599465ca1df30bf9822cc3d660c8b0ec5855ac4f4a2a8d04d487a643b320ce904a0874742dfa0bd89836c3004629a21d50622898b44a1a1e4104d4859043f36085b0f5d87dec110e1d691756858c47e4a0b491dc64bab61a121fd10fa8875d416ea0a49048a85524495a1d610ecc492b62bda0c8b054585a2c11660ab30f59877cc2f161e6b0b8d82dac13961589147a82c9419d209650e8e82f142dfa1d5d055782d0c3bf1262d860087a0c13062eb513d282afc197e1e4104d4879ac12d6156b0fff8590411660ab30f5985ffc3f3616cb0fc585fcc3a560bff042d87cd43bfe1ebb045f857fc3ad209ff059f87bfc2dfe0aff067f823fc3efe177f0ebf879fc18fe1fbf05df8a5342c620991109a83264127e15890b5f82c94137e09650a9c87d642a7d294d927a8fc92629b0d0905a885554101a1e87042d8776c2c620a91052482d24188a378d175a89e943cd608b30579876c43ac209089bc6c97d413523b8d8eb087664634a0c8a91c6c30043c76093b0a9d8216c14b61e5b04438261c2cb622d51b46c590416a23a8d8aaa82032551b08010af6820a43f4a1665197288c043be60bf30bf9823a41166))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21078ec28f81e178a09649703c7eac14d608b30ad985c6c2fd6277a9103ce1043bd93c078fcd85902580f0ae9047482292480f300704de8fa947175300797fd8e2ea400f152504b24ffee6fd60a4897fdc57b43f560a6b0459856cc3cd617eb143d4f7ee2c2615eb0ef5822cc1566171b0b4d8234c2d253efb997d876d42e560ab30435883047c7532fb8b0982cd47ad6253b0459821ac14d6171b0559856cc2d3617eb046989dee7a760b829dbdc57b42c2609ed0fd5821ac14d608b30559856cc3cd6171b0f5585a6c2fd627a505c18280c100623db0fce85e747e360c4d059685a4a70f720911e604a1ee3a3a080305c1481ee3d861d1c9fddc20042bda1fe5060a876d2777716130fa28231412c923bb8fe2825927b7709c30be2855e26b771ded046382f1c2b3a1d550f9e486ee3c261f9b0b2d8216c3cb60b270f538794c4e6226da9e5dc598c4c492cbb925d85eea69771db915ed492ee14b608fa9c5dc21b4507528bb8f76859b475d520bb84598266a7e7716130f35855ac11661eb30af58226c2f063d3b850185a4a5a7717610ec04d4ee4ca61d98929dcf4ac7c7627a5166d8280c75d53e3b8af68e76c1406080305418c0ec2c263cc10ab587acc1136169304d68d1aa507716ad0b764c0ee47b61f9d1ce5822cc165616ad1ae54ef6e10321e5895edc5fa43cb133db859e8567247b715ed0e8e87ef43cd608b306754e76e2d5a16ed0f368836a43b71efb04c24fb6e124a1d38976dc583c2fc21796936dc5f0c14253adb85dd8256255b709a705ad82cea45b70bbb19cd821ea59b71e6b0ab5822cc3d6615eb044d8a8aa41b7086d17554fd6e798227a505674dd6e18021ded1a20874d42a6a159d0b4a82d542c81355b8f2989cc43f460c1294adc26f4157a1d1c90adc296c190d3e5b93d28c4947525365b8f098231c158e085b0f2d82c9c3d4e27310f298218c1825385b85098208c2b39305b8f09879641776085b04bd82a9c197209a50f294ce6e10b6155b05538229c7f31359b8ad68574a4b371ec304694e66e2df61efb042d8296c3ff616a714b84da6e6f161782934dc216c2df53a9b8b3685a4a55371d370fdb8f8d245370b710f644f26e2c0617250a9c4d26e1a12095f04778292251370c8d0e984c26e7a161612904dcf8d479413f1b8af6833f472d61f82938dc55bc163e091f1e508587a463709ed0f76831b44356082918c94e46e2c2615eb150d8846e116609ad170dc5c6c2d25361b997287bb24c370afd13f54e86e10f21e78950dc57ac2fd608b30ad9877cc14d632e504f64e06e2a2a1ed4940dc767c11a215ce900dc77947c6a1fe31bf5c8eac3c7527eb84de87e0a77d71e65197289bac2f0523eb845982bca7bd708010b088285c2d5a0c291735827b263d716130fa283314158a3fd911a249bae5d8a1df29d75c7bb413da1e6d10d548bae3ba61e529e75c582412120a210ec0493ae100215ed0af582fac11661eb30f99879ac3c561d810e8e82984157a25e49eb5c7eac2bd616ed047a82e0a72d7179d04694a5ae1166216a98b5c580c3c71216b8fd587bb27cd716030b494b9ae2bda1fab0435822cc15661e6b0b958747415fa17b49a35cf3043cd62f0504f64a1ae10b61e5b05dd8596c158e095913d5c590412d2159c95d5c765c2fc21eb691d5c216c164d3dab8b0987eac14d608b30ad985c6c2fd63c4a90d5c584c135a21529755c57b42dda15890ef982fcc2fe608b3055987acc19d615eb0455855ac17063cc105ce826d43f7a1ddd057a4ecae2bda1f2b0f3589e2c15e93d2b8af682af4137a1d1d0f35855ac11661eb30fd5857ac11362a2b050189f2a5457161305c187bf4439616929615c5cd415e9342b8f5685a4a48570b530b494e0ae3f3e0c8d10c54c0ae3f560a6b0459856cc2fd63eca93e5c57b42c2609bd0e8e855ac3d66089b18e54d72e2dda08f50eda4e72e4e96161294e5c57742c6531cb957285a4a4397166d0f764fb2e12561f2b0f3585cd46f153acb8400857b4157a09bd0e8e879ac3ad608b305d982dcc3b6609d10ae8825046e9708610ec049d2e3be6171b0ac485a4c3cda09ad0b764b52e2bda16130f36823d42b1217f30ff987acc1766156b064d874742d261f9d04d6876d278970b830f7e85a4a6897171b044d822cc3d660b730b598c84c2ba12f8b8fe2827626f172b8b0af649e2e3bba1d1c9dc5c7fcc2b112b8b8b7a82e0c3bba0b9d0e8e4b62e2bda16130bc187e0c10060a0313c94862e7c7a3a5305888d42c2dca0c2916458b8d419be32c316a94b22e19ae370b0fd5829ac116615b30f99823cc64261dd09b85ce6cc6f6637e49d85c584c13da1eed0f568f42e14da0c6d10a94d42e185235b30bb28279465e63c0b15058335c3ba20b7304598e6ca54173e3511c68b54c19bd3c0b840087eac18d60a6b160e8974c11661eb30ad987d3c147e1f330f79823cc2afa1dd1066b8f8d42c521e3b1f928216c10420bbb0ec08796418320c6f0ed882e14121132f384008decc3f560c6b160e8974c11661eb30fa7828fc3e661df30bc587bcc2afa3213066b8f8d4471a16290be8878ec12760cdf1f928216c14b6082105dd855ec3b021e59045c855042ed20c190417831bc3c06092505c2858242b1217490e9c4dece58262d5319098337c5c6a0cd691d9c22cc2b660a6b1cd94d6ce40662c1314d94e6ce6e6609ec94d9ce2cc19ae0a9111e98eccc3e9e0c4513d2879ac2ad608b30f5982bcc2fe624b390118562271671dd105b98b6f411662f831bc18dcce3d5a3e930f764ecce4a661f4f1a998335c3ba2205d15f24d4ce152223d29299c57b42c260c451a8e822cc191616cb0af5876642b321f830bc185974107a09fd066c8747412ca156b06198a48a406727d3066b8b04c642537d39160859024fa70a9111e987d3c5726265291e9c5ee45c6a36d3066f4d74e10da1eec92e9c7eac14d608b30ad9879ac2e3617eb1ad14db4e18020d0916a987eac14d608b30ad9877cc3cd6171b0bf58ad94117a158905a4829247e4a1e3b042d8776c1776) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb30a8d8aabe2c8a1ee29957c24ec3a760a5b0aad855ec3cf62ae69c57c29ec12f62ae69857c20043d0209810f98832c44ba62d2e9d97c23e415092b2f842d8556c3f36087b139e4b4be2c263c2f0632859944c5e16930f56827f43e863dfb0fc1498be18da0ca30f718c8be3d9a222f98838786a785f2e4f0b094b0be2bda171b0f8d8226c11660ab30f59857ac3b56156b0fc185e0c2dfa1d1d11e7c5f747b9f1fdd04e64b73e100215ed040a82854159929cf8b098599465ca1df30459857ac3c361f830f71827f4194616929e67c27f45f152ccf9867854c43a6217510ea88fc92619f1ddb0bed8216c3cb61f9b046387eec648d2b4f8af68e93c2c25234f9f1a8fa027a9f3b0b1a3b87eaa6a9f16130f35855ac11661eb30fd58226c5c9f1eed04f6831b468553a4f922782e0c13fa0b9d0b49874742e4a29ca9227c57b42c260a8304ee8580c3a3a16930bce87ab43f8a08d295c7caf0c2bd9338f844d8f6da471f0cfd12cd4f63e10060c55057a4d63e13fa1f8292c7c57b42c261f830bc182d4c19fa155304f68747418d617dd0f598923a451f1613048987bf472361f829247c546c19c5388f8af588ecc2fd5308f8af585fac116615b305358814a4e1f360f04f68a86c3f560c6b0bc1822cc3d661e6b0f158c03a521f3a8304f64c43e10020cf10f64874842b99360f91fb87bb43f560c6b0535822cc3d6615b30f35878ac2fd617831807cd0544341200f99308e85c2ba92ff78af68297418ba0c4c9dfbc747457ef1fdd0bee82b3247ef15ed0b09829b45cae2c150aea877543f0617830fee8297416a63136937bc77b43c261f7b0593857e43fc61e6906318598c3ca6159d122887a9a41ef3a831d854fdde3baa0a5d0fc14ddde3f860c23100b4edde2bda2cd70459857ac3c361f830bc18278c3dc60c5d0bee8c4da42ef0ccd0aea4f9de3de624b2973bc2bcc3de62677845987acc18d639b2993bcc26c3dd922778f048d65c15e6347785368c69248ef0ac90ae84e1de2e821d80943bc7f0c6cb530778fd5831ac14d608b30f59856cc3cd61e2b0bf58cc82476f0cdd19ed4f6de2c2609ed109187bb24b6f1e69050c85672536f0c951d2b4c6de1002205d125b8ad942e36089b064d822cc3d660bb305b985acc3fe62d9c925bc20042bd61feb045982ecc3e661df3132e4dcde2ac2374a939bc57b42c261f830bc18986c3dfa31370ffe87f742d26391719734c4de2bda16130e8e8f65c3cd6083314b54e8de2aaa0b5117204c8de15fa1efd12b24f0de5ece1d80961bc568c2c6534378fa8854c2486f1dd11c1bc79ac11660b72981bc56243ea616c904b24bf5e2bda0c1f1aa08c14c3a392bd784fa85f2267af170d0f1a48f5e3bda1e130ebe82df42efa1f7d0ac98e0ac19ad21d78af68322c2bd61599041e85e0a75af39170b494ab5e159a16cd040285e8a79af33e704004b35e2e36161304f687bb476ae169310d285b243aa6389713528278a76af1613041985f4c2f0624650f714b55e2f7a0bbd052f4955e3c3609e29cabc2b242b1129578fd58d95c478521579520854d27caf0a5b06634b95e634a0a2a9b2bc22cc3e663a929d2bc5c343a692a578af68597419fa1d99178b822cc191524578400877cc17e617f3045982acc3d660af3066585acc580e1d810660824227b2f15ed17728584a6b2f1e091fd387bb2732f15310a9a882947c692197840085cc43e620c089b4bc20042bda15eb05f5822cc3d661e6b0b45874742a521d989c4bc584c13960beb04b285d4c3f052f178af68584c3cd6171b0b498eeec728e09cb0b2e87acc2d161d989c8bc22cc2e352917863c87a12622f0c8b0b65857ac73cd2e178a92858126c2f20470f764985e5c0223409d0bc7e543b012a178b3185672642f0a950ace4885e1846159c9e0bc752c2af12c178400877442ba20b91166e4a05e61ce1faa980bc2acc56cd20179f43856727fcf15210ec04bf9e2d4a16849bf3c217c2d5a15151d23827b267cf1661169d48f9e11d225e69ef3c20042b321d410f4c4979e13521d809cf3c76643f060cd904b24879e198e0ac7052d8796c2af6167b1573c75642e7132e7851587eac3daa15b504f64d39e16421d809273c7acc18d635d29473c2acc2de530e78459877cc46813f678ed0859025ecf3ca504004dd9e18523d6693b3c22cc3be53b678651858ca56cf1eab0b264cd9e52b615ec91b3c545414993d6784008c51c4b4e1e8104c085cc43e620c8905448a19c10ca2fa70af6827b410d62ffb1f838fa941566179d0b4d8234a50cf2fa71833c582413da3fa7995287bca5f4f09ad1f838d74a4f4f0ae104844ee9e2bc216e10b204ce9e11e2160891d3cab6c3ca53da78600877843dc2164092d3c869c3cde1d1f11a38d74a434f15ed0b098e29c2a5a172d0b87883047d4a086b17fd82acc3f3a172b0eda4e29e100215ed1e93854a416521df71c5d821ac7e0e0ab305c58be2a464f0b8518634f49e2c2626270fa282b14724f15ed1ae9821ac5ff63ea5055982174675126278af68584c438e24071c5d87eac10d62ffb1f528fc1c11660ab305f687e742f3a15bd0489826b43be6080b0b958fbec7b5615890eda876945a960cf5114d4871e100208110b088b31c6ba526c78b0987cac2e3616930501859b43de92cc78af68bfec7e0e0bed04d68b9aa618f08010af6874a42e521df70b87856242a4a1d71060248d1e10d63f070559826b42e563fba9ca3ceeec4f4a2d3898a3c57b42c260a430b218225c3cee2f869d23c21ac608e0c4c9923c30043bda1db904ac8796410321fe913d54a11e10d63047855987aaa408f1fab188387b325f0f35d30fd5822cc3be615ab11a0879b47b0f0b710f664b61e16f616fb063c82a12730f0c0105f0827842c8121879d4d8584a7d0f1e1306538269c6ab526878ef687e6c3ab621bb1a2c8216c16b60b330fd182c9c3d8e385a9843c2d6c3d8e2a409f83cb81c2c252f078b09821b46ba61fab045987cac2e363d3b057a4b41e10da1d951ae982b34520f1fab1883c22cc2b55) (ReplayFast.packedGroup 6 0x3cc10f7182f4c2f05636184468ccfa86c3160705838216c16b61f9b0463831ecb2c1656192c785a4a8ac31645062282b3ab2c30c010ef685ee4694a51618f2c82864183227aabf30c31143f0a1f8eb730c2c9c565e08a6bb30c5c6c113608b30f598552c3c963a1ab530c23943bf14a6185dc82ce2e4c316130b4985c6c113608b30f59857ac2ad627a510eb87e0c54ae3d96bc30c30243ff20964b430c30042f320c192030877e2c0c32edf05c15018614e21640bfd0c77f46b355fa1844182832df43158d051653e861a121e3b0b7d82924154a0984bdd0c2eec10f6085b0aad82a9c114e27310ff150e8619ca1df8bed0cb84c3f355da18af682e0c13ba1f82bad0c22cc3e663212b2d0c21e42af145a19e608963c76ed59a1849087602d343160d0f06824342eae34bf05ab50686188a2196bf50c315c14ae1f85159f53a86170a1f850f1755a8610021e0904848248470ed5aa1b4508782473861f72b950c30a49e4217bd042f8307c141e27a50f35825ac11660ab305798302c914158a1853682bb2d1430b0d0ae852286188a36bf205085d243c1140a19b5f829b445361f490f0453c868f020b0d2f108217c102e0b6f060f82e7c141e16b7219054c862fd20baeb190c2d4c7d25432184008b04c76161fab0635829ac11661eb30ad9877cc3de608f30ae8877446a8261218ba48564470ee0a08af10c20043b7a7a21054085a04102208971fdf5e8861002794132a09b0843d0209810b9887cc414123d6f19b35b086100277413de0877dc66ce1e6b0eb5822cc17660b730579828ac3f561db30ee887bb413da4f81050487dc4199a3e090ec05ef06100215ed19df824a42a520b2905fb82a3c3eee1d8f1d858917c168a1fab0535822cc2b661df30ba585c6c133608f30ac488c9c2ba20a6d0ba485e44199209f71acb833dc10ca1f850edc832942fd216f7111f9fd0499821f2317f0858ca99830c01116d831643d8216410650826142df61efb042d8296c164e16a71fcc5fd062c263ccf0b495bd061406160304a85dd06100215ed0ff2820542a3a1e6f06808220413aa0a2b0f15822cc3d661f730635857443dda0ac91200595062e1e37bea2a0c91dc3dd979418af68584c3c3a091d06218290c2c8608930649879dc9c816e41850c831629c8342410fd5829ac116615b30ef9856ac11e615d111a082dc415921ecca120c20043dda09ed053688d045b7a1df30bf98774411661eb30579828ac2d5616b327c087934141208c10fb8876029f0308010fc6876c4742e09d4a3c0c57b42c26728106218290c2c86098f05f7830fc119e085f056b876f4597e163f0b2d82d1468b2223f0f2d85abc3d4e1f8505d889cc412123cbb057985bcc14de08b30559823c42b561eab04e6833543c997281840095204150216810b4487a24102e336706868d53aa903530104948275c3bee0bf70b8782a3c3eee0a0f05cb834343b7a2cbf0ec78596c168a3459111f8796c2dee1ea70fc289cc4767e2fbea980cfbfc3aae0b6f060f87e7c2c1e0b9f0bb785adc129e2cbf0b2d8796c3d4e2fff0f069680414be3cc10b22879ac2ad608b30f5982bcc2fe646018f0482dc46a815a0185a28d164447e27310f9182cbc79761f8505d782ec411e209090579822cc3be6080b0415856ac6a820a6d0a928c43c2b9a2b8f0b2a4bffe58263b0b0fd5831ac11661eb30ef9879ac3de624b31e60856143f0a0a5f111f82cba7dff0d0d0ede826f4157a37bf17bf8575c3a6e0a770beb8abbc2b2e0b770ac287e14597e223f051b4bdfe48fe367f0ba285fdc3cde09ef0b2b87fbc66ce2cbf05a2879ac447e08b3049785b2c3f0a3bba9b3fc20042bda347f0ff28205413aa0a2b133b878aa68ff287f19b3491fe189e3ebf143fc55ac675e3f5e903fc9f8c2c253fbf921b8cd9a5f7f3cbb04fb4defe3a3e0b9f10608969466cd33bf9d658cd9c3cd6156b045987acc3f5617f30ac482b243dd93ebf84a78593c66cd36bf8ade85af42f7a085f040b8283c2d6e2fd6965fcee9c180134bf864a879542c6938bf8f04823242b1130bf8b6182ec413c60909058d82ecc2be53b3f8478889da567f08f10f044ccfe3caa1534919fc30043bda2e3f1a1f89cc42e660aa71b2d8216c177621de971fc30043bda0b2712ef8229a547f16930fe188baa447f165b17128ff7a587f0c291ea74d0fe142628771eef877b2507f1fc30f294c0fe10b60aa713984ff7e3bda1f9b0ead8216c16b60b270f638dddc14253ddf86098284c14c6221692efc216c2ab608c7043d8877e12b230b90f2c4bb7e2bda161304fe85bf42d2623db0eee88d7c2b360b9b0559856cc2a560cab16154837e2b66084a9fafc79ac2ad608b30f5987eac2fe6361a99afc7c942b11235f8af68277453952d5f8af682e7410ba09d89cafc8f5c2abd295f8ed18d0aa62bf3daf05de87af4197a1dbd06148fe7a74bf08010af6854a41652090118084b17e14d21f1105ec4917e3b160b8b045982acc10d620529fcfc20042bda164515778c23c4d3e0815050a854745b3f0d0104408e9bc116615ab174f8ebbc2d993e9f84fe8234a5d3f0a6d12004da7e3f821640934fc20042bda1613130f822cc3b1616cb0fd58786c3dda09ed0536831b42d2609fd0fe28754c170609650b718562413460bf30bf982acc3d660ccb0ab58229479820c390a948f33a4c3f08010af6877cc1016082b0ad5879ac798215290594824043e0226ef10298584c10d60c6b055987acc17160c731e6782b842d260c6d06518562416e21f250f64857343f2216549377c89dc75df0b7110d24abbe100215ed0f40826042e621f310e8e8f5bc2c1128ef8400857b417420c2916b787a04130217310f988747414123d6f91f5879aa5adf08010af68a9bc2a3a0d0104408591444ee0b711200899be11663a6f8fd58ec2a54df08010af68bebc2a520b290b22889dc16e2286f98d28762c3f563ccf193b4bebe2bda1d1d12e9855ac3dda33af8f59829b478293daf8b098c2bc539e308f0fc1827f42d260c6d065187bb418d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b2c5859526100208450b51824bcfe1216570ee89a2842e221d81052a854842c796e499007820029c9317fd3f4482dbccb125d891110828ac2c561e2b045982acc3d660b8b04e58eeec2b0a60490b2282e143fde09af110385bf4629216cf0bf48329443cd6049aff882e14135e092f0af6877b42dfa31490e8e85b3c3dba17e906528879c715e159d042d879a417760c58aec4c79ac4f4208b30fca828ac2ba965898bdc876e49a1216570b67879ace31327a104598764416e668a0bf44d3c243cd6096b0eb5822cc15660bb305b985b2c3f5609eb0ed98eeec6ba61585067795224c9126c898bdc876e4d1121656aa44c55f4b111648985c2826bc911258898b2287fbad1137b910b6752226bfe2092f3f848595cf7225f08bf84c5f8484a15f098b679f02412054f09b3f887bb46ba61fad067785c349a1264090ac2859143fde157d2e849f426170a09aeae84d14243f0a092ea684c57b43b7216cf06018b8828a134bf12e048e61c2fc209e105f087f54106a1f9b062d8216c14b609db04438576c130e17750506834242bda1e910b7e876243a3a16d13e04c7b74a3e15c098af685bf43a3a0c03253885b3ac81308011ddd85b2c139608b30f5987ccc3de60909189a876c43b015ff18fc282ec4777609091ce18272acfe3166b05d98772c777616fd2af852fc6a2623987139e9b984177622db042d8318c2cc658b13218557c62bda1d1d0f6e8300c2d9e1db90b2287fbca3e31ded0abe82e143f0a09af049785fa4194a21e71c578567410b60c230f3482a54138e16dca978c27b43f56086b0535859ac60ee08b30559856cc17660b6f0f99856ac3cd61eab047985fac3b9617830fc18eeec2ffa15850b2282e143f0a1fef04d7824bc2afa08010af6959c4730e17e1062d944c42cae0a5b061a87f543ba268a104c3909c42dfa0991067787474141a17110fee85f743f5a1d81049085732ace315ed0b7e87474180616cf0edc929c62fd20ca51a5d8cb84715d42718400857b4172208030ec0874743e2a1741062e82532f0e320f70b09854b43a5a0b2d106087eac10d60a6b045982acc2b6615ab0f3587aac2fd67bb18bc187e0ca76215eca5d8c591413c573b195fb857b2a7632ff71dfb58ec611f61df8a1d8c7ec42c817db1842d825ec11716db1852d8316a9b6315ed17c98584aab630c711b52596c63ffa1782a2d8c7ff411461632acd8c5554141969b184d88752293631ddb0bed8216c3cb608c704838855abd6346e128f0854d29d630c011e4083422ad630c010f1d854ec10b61e5b0eed8596c2a6252b185a885902c5631edd0ace50ac62ca664e0be58c76642b320ba90ed48f492e96308fd0ae9552c63c5e64b18ad4826a47a4978b18468824c2b1631ded0f098231c154e159d0f118794a81630c8b0b45822cc3d661e6b0b8d82fac56c96731852d8876a8e630c6304095ecc63cb61ea6ad98c20042bda7e310a94874a43bee170f269882662ba6315650582827e29a631613064585a2c11661eb3063582fac13da1eed319087e0aa2631d5b1843888fa826308030bc15f8c6f86220f706228eeec2d9609cb045987acc3e6641d0ad18c20943c520a910ea485dd4136209150f265f0c641820c4511e15b0c62c2609ed0f7682d4c61356431846382a9c54822d18ac18c57b418d60a6b0f59856cc3c5617eb1fbb5ff462bda31370e8e85e0c5d8a1e6aabe8c22cc10662120a3e8c57b42c261e1d048e8210c18860a430b218224c19260a970f3b855dc131e0bef0b4f82f7c187e0c1d05899b344188a681123685874647ce1598a0e8c20043de6168b3768c24243c121d990acc8330469cd46d1b96888d043be652d104598c45ae5a33e01132954b463be608b306458766448ae1598b668d7544119d4cd184ac87964476e0c12b268cf284c0224d910eed8c33c12b21e59042d830bc2ed21f9b2cb0829bc124a6b510b5782f143b0a096514bc82812d6a30c01185c877b2e6a308b30f59877cc18d63f92bea8cdcdc10015d51b488856142c8a0b850fc2858fc14de16af312882e84d0227e510abe8217c4c2e7010bf28c56243be617f3045987acc3f5616b30f768c84c15ae17b939c89e042e4a3082d111f88cfac4a368113e285094687221decbe28d6a44b32215890ef982fcc2fe608b3055987acc16e61fab0af5827ac2d66178324c88217c10da0adf04819ee4415ae17b90bf09ce42f72308012dc8c7744d1421d91166e5ce463bda38510eaf90e46c0224d911a529b6464b6e1e58a6c8c2eec3f76085b0f2d878ec2fb6209aacc8c55f410be49918400856243be617f3045987acc15e60a2b0b59857543f2a0ccd0ec0876c414115a91940b87bb2d5230d090f0987e6c2cb61d5b042d8796c16b61ffb0593854ec3d4e1ec705248f8d44e622207055287f8ca1230be50631830943ca57f11a588856243be617f3045987acc16e60af30b5996c463ba256a1345052c46da221eed1acb829ac2e9215b304799a282da2308c9056496a82ea231fab06359944611661eb30f99877cc7ced6911b408856243be60bf30bf9822cc15661eb3057985aac3f560c2b0ed585acc3dda7811040087dd498221f710ec0883b410021ff105a087932982308010f0482734e02244118f1085952f023086d056f5604642ee1e08b408c29b416e23616b808ce624100150118bfe82832c02308c705639ff8610b61e5b0eed854ec413577e1864699f82afc30c450f4c59f86180217b90bf08e184118e0ac70f638216c3cb60b5b0eed854ec3ab63e353af0c74c4728271e0b2f0c7f5c2afa1776bcf0c776c43aa085b0b83832d2e3c30c910b20547861a122a41046382b1c10b61e5b0eed854ec732e66e18fa8829228dc362e106845eb863b1e0b450fbb5ab863f2e0b450f6b5cb86177a1e98a970c31b42d2562e18b038241c10b61e5b0f1d85f6c14923e351a1b593863f2670e0a270c22cc15660a4b0ea59968291c30a2105705c3863bda1e9d04ce87c5c2cee395eafb0c584c3f560c6b0535822cc3d6615b30f358546c2fd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56f938fc8fd7a93f3751116a95c7e6adf21e6b0ab5822cc3d660af30bf98e2fa9df315b93f885dbe679821ee2ab7cc26e44f4a5b30a37cc2244780d7af98eea85754158217210ec05cbe6137240f8a97cc2dc42b1162f98bdc9094285f308010af687f94102a09d4a67cc329417c974f98635827ccb6f164f98bb6858b4192a7678ac7ccf35cc1f168f9984782e0a91f31fb906025c3e6185a2686a87cc2ee4f16160f98686903e62f7a5b30bfbcc57ac17d617eb045987acc2b661df30f79829acb6f338bf0f765ade615321d610f8885762a6f377e10aa290de63cb26b5104ac575e63f367fe10b2d535e63f567511045987ccc4ca545798400877cc2fe65bb9045987acc3b620af30b598994c52695e798b65936e413954e79855687522ecf30c010684877b43dca1d650f228f2843bb60bdb0bed8216c14b61e5b0fcd828ec3c760abb0add87d6c190e0907049a8555412aa16410bf885674192209690fe0829643a9a08710b8c855d4149208d115eb56ee63be617f3045987acc15e616b3132982422fb731eb305a5576e62bd60beb26dcc22cc3d661f330ef987bccf37326531259566e63b0615eb225c82faae3730bb10b04546e6100215ed0b408204418221d1d1c1b82742ed7315ed0e8f883044b4a1d1cbd5cc21e43af15ab985b987eac8a814ab98f4f876f4183d52b984d68f65c8573096d0ac45f2e610b60b7b0b7d8a45a99730c291ddd85b2c139644b9845987acc3e6668b993299074291730c29294c5c2e670c220511cc3582e62c1a090d068682c343ede0b6f33f08595aae73157d110382dbc118e0cc7056387b1c1a1a085b052d8796c16b60bbb0fbd87fec3c8e0b270ad387bec3f4e153b0f538756c4e624e3904979b8e42cae3e353c945b8e62b727d98a71cc30041a121e1333ec821642d5216690b2087ae445c208fd0afe87dbc807258390ab285a94154a1e53052487f0c175a15d2ac1cc784c17ca0c25057c8794c18c66fd8a01ccf8d42cae08e13f145bf662eda09850409827c4df4167d9860085db42ed20c190bcc85fa42c8216cf0f2085ae46ac266d90bb2833947c6a16570470895842ffa41d9343087be43e0a081330ecc5d34145941d98f098578c3f861e530e998c1dc3f5a1eecb36cc57b4f25208e11d248ce44e3121d1cb96cc784c17ca16a506829f3663ca61fc30f7c5b36618021ded3b949546416de0d0d332c85da418320a190bf485b3c2d725959061494a64d5521fef05dd85eec10f6085b052d8556c3f3608c7047d8551c114e16410ace8767412d24329045985b2c77761f8528ac824bab2b30c010ef682a9c50d61ea6a8acc5db44e623725061187f8c3e0a1e630516829c42bf166598ef68784c3cb20bbb0bdd87eec10f6085b052d8796c2ab61f9b05bd85bec2e0e08c7055385e9c3eb608fb05038321c184e08070ac38551c114e71993c94828a42b72439931cc89cc49cd20c630b318794c2b3a58b138b458e66a5321feea1ccc24bcfb3308e10fc28eeec2d9609cb0ae5822cc3d6615b30f9987bcc11e65b10b8ccc7f243bca17651f1a8595c2b7208e1294c87fbcc532092f063c87e14190a3bbb04b88970c13955299bf3499ea2c5330c010684877b43c260c830bb690c6418260a8504c29ee8411f209c905118308c19f21fc30524828b42b3a1e5305fe825243c9209f10ee6874cc2c820d030fe0832d42d1a0b7504ca50c663bda176d0f318598c2b3a6fa11b92554661a1215ed0ef682354185266e90bb2833947c6a16570adc82c34d5520bbb0bdd8216c14b61f9b051d829ec12f616fb046382f1c154e08fb0ae39f6a4b1d262693f3487fbc97e272510eac9efa42cc61de30ace876743cd223db1194877e417ba08b30b2490ca4149216cf0ae482ce2f7d30c010684857b43bda1e1304c29ee8413921df1061187f0c13420aa10ace8794c3e7a0b390f6e85ff41a0616cf11ed833bc173a35d304288e49c60554ee99ddd99024eb4216cab374dc2a4d5520bbb0bdd87eec10b60a5b0f2d87e6c2df608c70553823ec2b8e17db040387ae4fb5253692c74c24bc3f0a3bbb0b6587b2c139608b3055987acc3e661d4b063987bcc10020bb12ff8879e42c1232130ea092382a6d31ded0f09961a42cae62693f3487fbc4e624bf127348778c18c616630f2985674e2d30c250f3487be4160a0be4bf34c5914798228651ddd539a63c267ba10fe18794c2d4a0be50bbc82a12d4d315ed0ef682e74615223dab134df8a464261f330ed9822cc176615eb0eb587e0c2f0617fd2e04561a62bda351937d487eac14d608b30ad9879ac2fd636c4b7d4cd74c70a20cef1e5087dbacf5315ed0b228eeec5c7209cb0ae587acc2b66151b0bf589382fb530c010ef685da418320a190bf4859042b3a16cf0ece825a43d2a4329045985b2c2bd63bbb0b2287e143fde092f061185b7411fa1f832ed088f6ad55309591a5d87964da5216a90b6785da4125e16b90fc28eeec2d961ecb045982acc86520b8b0b7e82762e1531e0d048682c3419de1f6f0b2b93644c6521e58bb94c30043bda1e3b0a9d8216c3cb60bbb0b2d82b1ca2c20958b194c5da463d543298af6879ac5e522d60b694c77b412b21e59139e879a414323050bc94ca8a42cad59299ddd85b2c13967129845987acc3cd6151b11305f8a6b6620c4f297882ab42d5a1f6f3ae487e0c2bd61deb05f585fac3fd608b3055987acc2b660bb30f99879ac3ce60b8b0f158572c19e66e491ddd82dbc2b0a6c892a4482e14135e08010eec827642d521f410ec087c44d14209910ec885b3c2fd20ca5062c82eecfb93085b053d825ec9b931d59059c5d726100208fd272485e0c2bd60beb0bf587fac11661eb30ad982ecc3e661e6b0bb5878ac2b960a6b06798eeec6ba6158506779b92416de548905c2826bca99217b90edc8595cb72216ceaa64c20042bda1ded0b7e874743dba65490ff797fc4125e7f090b2b87744d14217110ec082954652215210b67858f42fd251f10f9185c0c9a920c591a5d879a460a23986a6a4c2eecf742) (ReplayFast.packedGroup 6 0x1eccb5eac57b43f06178316c5936c4479e0902beeacc0c43d555dd5931785a4adbab65d51c28537562bda32370b0955756440e3246b2eac57b42c261fab0535822cc2b661e6b0b8d85fac3f0632370bc157b5614da1ec8b76ad63e43e6616b325a2822cc3d661fab19c756b56117a72a0b56ac5acc2ad648d4b96ac584c3c36091b045982acc2e36169b0b499d3563f8a3e9eaa6ac7f1413fa3f1b17fd5e35617fa0974ac6ac7ccc3cd648d593d297d52e1ab0cbd0f5e87bb418da3d96bfaad57e4440d5f55932996cc2deab0b8504f482412eeab0b8f05678267c3dae175f0b3787abcc5f21edeb9aad0ac43c2553558af68584ca0aa1e1d06218290c2c8617ed060e82b5c8fa276550ef985fcc11661eb30fd5833ac3c3616b33e2a8c84c84821fbcbb2ade054b8aa08b305b982bcc19d61e1b3e2a87ef411c25ab91f0096412f8ab16450b71571563e663213277c8591484821fbd057585bac3d6615b3242ac7dcc13e65904a82ad7a54df2a085704ab8c23c60296f95b5ca8c6dc45ca32133e0a87ccc13fa08b319a85ae562c2609cf3aca996543be61ff3045982ecc2bd60c9b30ca5d65613fa308f0fc1596567f2616130fd5829ac116615b30b8d85facc32b7c250b4950656183e08e1292257a56100215ed288a8340411021fed050e8255c139e729504709dd02e52b1613358a87eac18d60a6b0b35822cc3d6615b305d9877cc2e360aeb047985fac3b961fbd0b2291c542d2616030b9282e0c12ca16d904e885e442b1147158fe282594164a2400b58acfe4c3be61ff3045982ecc19d60c9b18af87ef2da2b0c010fcd82b6c7ecd55158f098581c3c0e085b052d82a9c922b1da70ae98794aa22b347f3f0a899bc3be57e158b099f794174a1645320a9f05410ae3b0b0fd5822cc2e36099b0b498580c18da235f21b25f0562c2678150f76831b42d2639571a2559056dfca3f933c0ac7eac18d60a6b045987acc2b661f330f79823cc64265904b7f2c215c13fa3f930fd5821ac14d608b30559856cc3cd6171b0b4d85fac489e0b82bef2d359410ae50e504fe87f14c5ca69e53f728fe4c754a5da0b4f2cd1ac79821e6b1faf822cc2d965e64bf72c8f6c7f26086b0535859ac156615b305d982e2c2fd61dcb16af82e0c18720964b172c77cc2fe608b30f598762c2d961fab0af5855ac12ca45a105c19768418722d5f11ed543962c265f650b499fd964cde171aafb2c57b42c06172524a297594a6ca43650aee831b43dda1633105d87eaaa6cb336718929c04286cb23db0b7e9a3e2bacb3cc1215c8fd7a9acb1613277c8c84c3e6616b3045987acc2d961fab0bf98226c13da1eed134997996606e1612b732c20042bda15810a94874a4165217290ab387a3c12021f01040e85874a04a50a5243294194157217b90edc82e5c2b120cf7059285e442c7148658f2288c9c13ed5065bda28584c2d2652a53ed290714820a1fbd05d09ee9466be3b66bdd2c584c2ffa0bd306198580c140a0cf72538827dafb4b1ed126d282b848c094da58ede8763c3d7256a524a282e0ce54a0ba10b6a857f419ee1e0f0b9a82bd41a1e55f926c8975e4648d56a58b0982f4c18661603050282594ec4a0cf6b952c5c943c7152a5853282e9410ca16450fc282e143b1e1fbd0b7b827dc914a0b9731128c5ac19ed48a584708bf84928950a58b0997d14d84a7b450b499f09419ee5a253492829942c8a1f8505c285e0c3b1e16f704fb82f4c194a17e92a4282e5c11c215d10eea9bd042e92681105c682822d24b161320e287ae42f065b4506198aabc140a09650ec79d89613ee0bc5065285fa4a90a16f6ad12c5614f5c21e450f7182a8c13ed6225865285fa4a9097c258b5c8580c2f056c258b0999094b04a5425bda285a4ac84b49450bc1856e415c158258b0982f4c140616553282540962c2608bd2fa29ed142d267bc523e2959142c8a0ca30f7151f16b78a4204bde2d7b143c1d5bc58b0985ff417a60c3305018580c555e0d0f067b8763c440e0cc7052d855ecb38a0a651e2056716140a09f7065285fa4197208d120e2c2e5c11c24104af62c584c2d265b4515578763cac8a2207066382b1c14b61e5b0abd859ecb98a17830bd2858cab98b17fd05018580c1a1e0cf72afc82e5c2b7208e113779a284170a09910eac827dc194a08b8afa2c584c15721db90bc187e0c19ee09fd1f355ed163d723cceada2c584c17a64204a5a2c584c3e6616b3045987acc3f5615eb044d827b43dda158305a994b828a8b08010af687f94102a1ed4a4a2d84142b0a0a6505d2831142c8a1f8505c2909147615764584d68fa4aac8b1d8f0abe8283a8c8b0c5b0b2d8296c3cb6157b0b3d93722a48b09573ba08307a848b15ed0fd5821ac18d60a6b045982acc3d6615b30ef985e2c2b561e6b0b8d8266c17161e2b0575823cc2fd6178305c1822f4173a6b85050e90be43f796b858400857b42eda6d050494854a43a520b290ab38775c17ee080f0f8782a3c3d1e161d0fbb8763c13ee16f70f1c87ef419ee08d5065285fa43b72548505cb9a2841322174d0ac69d214145a5e2136948562445b60a6d0f91858ccfe817485bee48791aa90b5705165f87e6c2cb6085b0f2d82eec3ff6153b0f53831647c6a273105f28209415f26a90ab82c784cda52772905dd87eec7c6a085b0f2d85bec154e08071398942449cd16d058af687474ea0b15dd0eee994162b12450585b8829b42b99590584009a2843ba261210ac45441618da235eb082dfde4cc0941058400857b42a520b2905cb856e49622286eb302d0fe48c0b1fab0635822cc3d661df30f7994816a5f21e08b102cc33c598942058f5c85e0af80b1fab045989002d80b172504b25301618021e55041698d8493625eb10b03878a410b63a37237c874c2c00b08010af6854a43a521f7704dc85a62eff30c8b0b4587a2c11661eb30ad9877cce9f14bf9aebc93644abf25378b1fcc57f4170543f9b61887ae417055df98e8e8228c2d254df98f299d7e63f861fe2aafcc7b1cc0220b5b0ead8b2fab3f3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90d058682c3c121e179737f685b94c6597fed8536854943d916fed8614883dc188a45f50b0687834121a160f05878243c185a4d7922bc9ee34975a58ed0ee285594a5da72ed05d0856643b3264ad0f54856a413520af70f7b8f494851a430d0afb8216c3af6083b0fbd8796c2ce209fb0afc8778c150972edaaa6952b2a5db1613041285624bcf21ef7053682594da1a1ea9057687c94d91a342aac76da5b41522158905b8829b415da0aad0f569cdb4174226530e9887ccc17b608b3052d82bcc3e7669b10b045cdb6100216130acc876643c120af3045987ccc1016171b0b4987c943d9209a91ff35a5b6c95a0af72aa690a341742085b0ecc820ec3ef61ea90b3885be43ded666d8fe485d9419ca1ee5304685e5c188a45f52916830b42c1d7c6da6969a1b43f921765067287b94c11a1797062285634a459686d862297eb4a11a1796a836c2434cc1a3beaa036c25943f8a438cafd6c30a441ee45f50b0687834121a160f05878243ce75a4bad85dc952b2e75b1e133196976e4f71a66ad0548979e4c95a0af7287c8776c2fb6085b0f2d825ec154e1f27218689cc414261e2504d2825943ca60bc50fe187bdacd5b64ad2ae692ab415ee085b214652ab617f61ffb05939e2b417ca27310b538296c2af6430d2a56c2bdcc95b5db93dc69d532f15b1e130ee282b94142616d33e86976e4f71a5d4d3ca682e8415ee15990ecc90c34135215a90abd8f49414b615f70b5394832c65b1d650ea2825143dee6d0d0afb534b62b1a662d0ac285b943dca1d650ea2825143dee15f70614883dc2c1a1e0d048682c34161e090f368685e5acc5b4fcd0fe485d9419ca608d0bcb83114a45b16291f1a878a43c76093b107b8216c14b61e0d041d87dec2c76157b0f7d82c3c2ce26d8d218685be42bee0af7270687bda9f9b0c450614883dc8bea5db90b0687834121a0b0d0b0782c3c121e17973dc69cb343c4a156538e6957369a9a0ca52aa6857dc17421599325887662e39b1e130548979e412ca0bc5222687bdc15ee50f904d28776c17b6085b052d82a9c11f67cd8b966d7534174215990ecc91d34999a794d057b53336861a097b0ebd8216c3cb609a90f54856a43bb6083b0fbd827ec3dee3d25287c857dc15220a850b388578c2bf1474d8ee29113415ee0bb920468e66c150a09a90ad48f4942bed5d4dbe26955349a9b0af73aa6d1134f299554d85dc90a3440622cc4bca6c2004e29a265330e88d4eae29b15ed0b0987ccc2d661db3045987acc176616cb054d8226c3ad609650b9285a4c949b1ead04fe8760c11a60c03103d5f1361522758d2f3c82ee415ee444d247a82592889b15ed0b0987f14871a1e991a9d833a42d661db30f5982ecc11361d6b0b49874742c0616fd2cdc5ee3619161e8b0459856cc3e661df304f99e6e2871b15a9066c8a7943b056d8db7ba877c41909758d8f09874c43bb60bdb0bed87f6c10b60a5b0f2d8556c12f60aa7049387c9c180e430d139882f9415ee1dc5051282094c3ea1e530b9191cc42bed628d84a087b62851b0d090f1d8bcc2b91b0b252f6a5b2361002171b044d9d98411661eb30bd88322c2d663c36a446c292c2e9648f8a846c28a4c11b0b0d351a502363c260c8305f182f943ff6085b04bd8289c861a3e250b9c56c361a1a6ed4b586c580c2e4a09650b19882ec2d95430d846892982fa1b0a230be185892da1b0bc530fa82bdc11a24a6104bd8216c3bb66735049882e8416221ea905e28766419163065054553836124a1f6910b255836a9ea1612b306d37543f05460d8b0987d14118a0cc5056285c245451520da4fa8794ac41b27a50622967e43ad62125132953036454a3f5eba06c7bb418da6bd4b206c2994188a164f06278233c3eee0b4f04a783434bbea20f6bffac22cc15e61e08b7fad77d410be0a0f04a789e943cd6156b0eb5822cc3d660bb3057985fcc3b6626532300577d61a1a17bd06278233c3eee0b4f1a3f517d61a1a0ce1397c567d610be0d0d23e8527d616660c630609547d6a1f215ceb0fac7da4124a24c4bf7ac20042c260a810b4487a24112e081705b38343419c223c30f76827b418da726105a987e0c17d61eb30f79878acb02154f5b2ea89cdc3dda09ed0af5831b4423548f58b9282c942b1217f3296887acc2d662652b7bac798c15094f758ef68784c3d3a099d0ebe82df42efa1f7d0b8b87c5c2cee0a8f04f785c74193a37ed39aa535d62bda161306218290c2c86163f3e2a829b416e2322eb8bac5614188a1f850b2282e14eea95e7585d882f14c16a313d0b04559d619d626770575519d63f567a758459969d62b562401253ac29b4a76972758afe8dd9aa4eb1f251f03589d611aa17bd0ede92ae42c9e0b45061487ae4fd6a091f31da981d4174242f905159cd443c556075a6da85ee4df6a55b50b0f5bed62bfa231b0fd5821ac11660ab30ad585cac3b6a7645120094ed616e216ccb1dac5b2c3b9608b305d9859ac40a54db5a0ca8255aeb6b17b9282a556d6abf24d912ebc8d2943cb232472cb09ad44139e1daf2b9a874bafd6b161306148ec2c5e0e086d168387eac2cd609130fe2822cc176615ab050d8772c9c6942b58b09877cc3fe608b305d985b2c193664b59083874942d2578b584fe87ab476f568b58f718278ce16b0cc30fa1977e2c16b1ea90f3c502d613da1eed0f568861ade6b75e1060053cd613fa1fc50eec55cd6124a2106b39ac7c346989473585488a26af66b1eaf0b3782f14400d4b3585dc8b312e66b08c7042d8221c104e78d4be9acd3842f055d35860087e6c3d0e368cba9ac590416a21ff4b29adecc42cb545358af68584c3a3a3d972be8879aae26b0c210f64544d618021ded0faa85d5450a15e358fd589d9cf0294e358b668ab5c2f4617f904b2518d610020c210f28568d62e0a16f8b51ad6cc475261f330b59822cc3d661fab0af58226c7b6e1782ba1ac30043bda1f9b046382f1c2c82159d1c3082d542c321f3cb01ac57b413da086b055985f2c3d560a4d0b2687974112947d58b09820cc17a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30770eea828ac3c5608b30f5985c6c17d6178306148f6dab787174d1d419f10c10ce45c30bdc82ee416ce1f670b7e8c0542b521deb11a8857628b8716132801857ac3bd60beb045982acc3d66178b0b8d8266c2d361e2b1e1787b543f920c650aca876543c2e58c30b49831b419da16ad050b8f2843e1a1ddb042d829ec12f61e870ba39a30ab1871ead11c75a30e2eda1dd306368f26ca2061f670bfe82344141a0b6d0f5287564117167438400857b4b30642033ac19e50c2d5a65d51c0d85454da7a0ced0408858448a6a0bb50fee9f4d42e55794384009560c3fc20c1105088584412ce09e70bf38745c2e2e0c970f4b8285cb7061e171d419f10c10ce6c4305d0857542f2a0c293fe85f10e14525c43b05e922f2d8871613382182ee43ece30150af5822cc2f16171b1e4d85a4ae0870c293bc19fbd411660b4521c1857ac602a1f66bbc1c57b42c261e6b0b8d8266cf2055b838af689b1c7e7608b30e8e857ac82614383aafc93644baf255d4b6c1c5ee41772178ebac1c299cab073a8311728cb947615798393b38cb92b3071ead06148a43a930709c33a6a5c60e100216130b9887cc4196208890f009a00ca60609130f5692a0a8d0715ed0ad5879ac6f4209cca541c57b413fa3a83205887f143f0609ed0af5877ac7bf60a29045982acc1386098b0ad5879ac2ed61e73068582e2c3d561d1d052688d9cebfa1f110eec82f642ab20a690674858f415aa1598a981c57b42c2641030af585fac116615b30f3585c6c13360a6b3c81c74742d261ffd06369440ae2071fc311d35440e3dda1fa50b195040e2c26178323018f65c2d261f1b0559876acebf946038af68584c10661ffd0e8e825ac15661dab0f665080e2bda16130515878ac11661eb30f3585c6c17d61d1d32d885a4ad0071d1531fe9800ca00716fd0fc15800e2c2615eb0ef585fac11660ab30ad9856ac2e36099b0f55829ac2d260a4d23ea957f4785d63fd8f5687b0c19fa164d0fc18d3843d5575fd9ee7857b2abfb1fa50476858ca8bfb0c6d0b195e7f617a617dd1ecb5a7f6f5f20800a4fec57b42c2608c30561977e283fb08010bb8878242c420c04a77ec20042e621f310b0459bf63bda093b0a9d874ec14b61e5b0aad8261c158e1f070ace822d412aa0b0304065d3f62c26577d327ec54b43a5a0b2d067687eac10d60a6b045982acc2b6615ab0f3587aac2fd61eb93dd855df618526b7cb3bec22cc19862556bdbec20043a82628cb5bec584ca2fa1f45046287ae4a531437d8bdc99624b17a527d0b2b535f6750646dd34be555f63c2616a7248a515f6190609870b1397e82d2fb15eb0bc18b0bc7b6d517d8f5c985f62c8a5c7ca0bec330c3a397e7d8f5c883dabcfb215b0bdd5b9f62c2616930be9820cc2f060a650f718786c11663e92a53ec7d0c2d25727d84a98794aa4fb31253ea8589f6174217e120d085f5ab8fb15ed0b099eef413da1eed1dab9bef4116615eb0f0d87e0c2f061ee304f18554c2fba0c5d3fe85bef62c261e6b0b8d85a4c3aa6346512c75eef62c261fab053597d84116615b30f3585c6c2fd66560aeded56f4177a3f5b05a78d53aab7b49bd1aa79dcf4148a0b670beb883da937b20c105a782914a27961bd840087af4197a3cc11794825ac3ad608b3055982ecc16e6090b0ec587c2c3f161db336449d2f415061dd904ec8250414d174bd8400878e42a7215210ef45e2f688220800ac5ec7e0c9a121782a45ec200410220c1104e8582f616e608f33f9ec22cc2b66171b05358f0baee7b3cc1289e9d4f4785d473d8b0983314158a1537399e52cf66ec21df2b99ec5c243e266cd9062750cf6148a72e0be9ec27b4a5721eecb69edb754827a32e4ba9ec5c6c113608b30f598786c2ad62260b49ecb0747615493d8f568cd7c2d25513d8fd59c4a418d5413d8ef985fcc3fe608b30f5982ecc2bd6156b064d941b2f47b0c010f0985db42c825d3505a8855543fea153305b6570f61a1216311b5299b82e87b1ddb0fbd9a9847941443d8b4a88b54b07b1df5049a5a0f618020d0933f08e1842cbe08c7056387b1c10b61e5b05ad8776c2a761d5b0a98874c416a21f51180c5cf76da5208e52eee58f76180229510ef65f77614321f3caeeed68d42cb16ddd8ef68567470c20a1904aa9b4a43e7a0bbb042d82f1a93bb0a9b0b4d822cc15661df3043597b76454a0aecb76ec77b42f7238811c309b642cdbb15eb236ec22cc2e363c2ead6edcb7412c96add868682c343aad72dd8b0985b2c3d9615cb045982acc2b661e6b0b8d8266c2d3617eb346e963769eba1692b46ed29342bd948dd8af68300c14720c390e8e856a413b233c50f4c53d762bda0c6d0b01858cc3b0615a3171056d7619360bb31dc552d762d261d1d0b0198d762dfa1d82a1aec322c2d9615eb203687a629abb1e130ee98580c3ca61d830fe19d2c2b2bb1e1304a9827f43ca61d83063185ff43a657e5d94d282bb2bcbb16130578829b4120a295f05765997618021ded0a988776c2fb6085b0f2d856ec14f6097b04638549c154e09070f9387564167208b9152089cc4be3a15190ad085c0c980a159d0fb1824d411ba1fe2a7cec25942f8a15891f4987b228f3b7cb1064582a2c2d1608b3055987acc1316171b05c58272c2c261ea927068841c2ab21d252a125e6761a06159caccec7514128a729ca4cec22e42aaa0b0330cecc85c1269419d84b5855ac15661eb30bf9856242a4a0af10536855cc18166a9da31a87b22953b090d36ea5ca7641ee1e0d338e58a7614f6167b042d8796c3bb6165b1ed38fa02a93b1ee12758592763b320a8b0b4587a2c15661eb30ad98752c139609f33c30879e2be3b4a61045c82c0c1631771d8a92875c43d91671da88e8994c3e660cb30b59826cc11660ab30f59856cc15e6154b0b65855cc181617f304a585624c95a5e75231a878bc3ae27feca88edee342b321d990f54952c2bc3b0c010ef687ca411520ca905548575c2fee0c0f044785a3c131e158f0fc083104113a169d3e36999b4185220f70622858343c1a) (ReplayFast.packedGroup 6 0x4f0b8fa18e792ee1708010b9887cc4116209b70acb876dcefc217b90bf0975e49b2255f904ac87964b2c2324721bc85aa42ed21e37041b828dc178a09250ec2879e451c20c04bf05c30a4941642f2b705c340ce8694e0b8af58774c75ad560b8bdc876e410ad460b8b8d8266c2d26172528825282edbaa45f33e055482e2bda0b9d0fce876d2f81716ad1a359b02e2bda388f0b568e14458261fab0435822cc15661df30ad5879ac2e361eab0b4d95fcc3b625cb33a8288f6aafe708010b0987604dbe616930636857b43ee22b8f0e8e82e743f3a3f0737915b7ce2bda1efd2ed087474cbe71fc52c61517ce100215ed0b9887cc4196260f30b568e144b4e630670435829ac2c9a1f850559856cc2f3a0c1b0bf588f6c3b861efd2ed054bce17b2085d053450bce10024c730b9887cc419621e0126be983cce1e544f38b0987eace0e608b30b368b86ae1e760350f5693dcac1e716450f5e832f455dd5f73ba7e8d53c79814f738af6919ccb2e61eed1e17831b42e361f1b045982acc15e60c2b0ed58586c9dfa0a0905c2915cc139a1ddd3c5e515ce2bda15dd0bd1565ce2c261fab0635822cc3d66082b0ad585c6c3de616930504831b42d9a2b8f3c5e519ce6ba6086d3839569ce2d561eab045982acc2e36086b1e17509ce2c8a09092e3e8e1ec15e54c73b9d9883dae8e7160705838216c16b61f9b0463831ec648d48738a9285622e0e715ed0fd58fc1c11660a8305ce824ac2e6a3b2abbd9c2254129957b38ec282412cf671ead24c151ece2c261693050187c94c0c14bb39f1a9bcd2e76708010af68e23c58266b3337998ec2c6a9e1fab0435822cc156609730ef98202c2b561eeb0b8d8266c3d56169b0ac4829b416e274b315c788f6c173a3f070f568fc6cb96608650ed2876c4ea223da50f64572ce2bda1f9d0bce82532e96715ed053682dc4571e23db05ce9a3e4569e70b38b098240c18660bd30f648c43c3ca16f339a3587ab44ba670d4ab99c5b2c3b9608b305d9859ac73656b33af1a8ec2a96674b3d19725ccce2c2617450fa282314198a0ac50af3854dc3bee17f70f37827bc2bde1def0b848344c3e26174d38698595c2f7260330f06824341a1a60b9067787dbc16de55f90bf093644baf2537904979d0cc3fde084506149f9a4b251743385a29c2a48e7a1e590fe4826bc9d42176904788e5e4420d6033a5499df4c117a7c930abe9178c16dd77d3b949830a42eda6ad3046a9178c66ce1e6b045985b2c12ca73e305d08b2fc9e420b850fc287e6c2cb609af04978216c3cb61f7b0ffd8791c164e153b0f53828b47c6a273105119aa443fc60c710412974c417c96ad385b785f848e7a09af05c2825942d9609cb045987acc2e960c730f799902411e241fd0b04876c415c170d3851482c3495265a9305d0922e43fde5393046a9c2e4730e09e10fcd8316c2cb61d5b042d8296c3cb60b5b05dd8271c2af609870be3859ec3d4e1ec73f1493ba4bfe2273105c2824bc135e3fdf061a87f54cca61db927099144c2d9d6653a129833bc6ba61fab0535822cc2b661f3304798b05a84a74c530b679be4c11665852a629c5fa4194a0c5931ee8756416061738ac29c2dcc3f5615eb3534857443dda0b8304c887eb4a0216f938af6877b42e16178b179482fb43b3a74bd0ace85ff42cc67ddca9c9c200416de45e304de8eb2c66ce1e6b0eb5822cc17660b73057985b2c145616ab0fd58206c3b661dd104b2827b43dda1f8527c08770cebc647e32cd05ea4e3b7a45e2ad49d504ca5260b6ea549c2d14e52748b90ff754a4eb92608bd0abe9f24ee9fa1feeae49d9c4c3fde4093239e826bc2f0a09a304b285b2c139608b30f59879ac2a3676f8a049c76e42d9e6a1304b282e14108a61bd3a7e59c4e11c64ee905c2826bc8e7a1db90b679384c8a267e29190987ccc3b6608b305d9857ac3ad658bca289c57b45abe23db17948277417ba08b30f1c82dcc3f160ab306599684a9c271d8b05c5822cc15661f330bb99684e64266c88b509c5b2c3d9615cb045982acc2b661e6b05c585facb17a2d5f17945504e11aa45e3045e876f466ce1fef0f35875ac168a08b305d982dcc2d961db304b29f544d912473d3e8451f8e10020b150ba0827543e9a1e4cb9f1d1cf48c1a09af0fe482e1412c95de386148d53adbc717e7045b85622ebc708e105045578e16ce17d70ac45178e95461585053285994174a086526b187f842d121e8905338259c13ce17e70e8b85c5c192e6ae33a7e87a5ad5c716132b068285cdec60ba132719d98c96461f830bc1827b416a66662b271c57b42c2658310f76831b4cdba1f83052e833f43baa16931c8b828aadec77763062282d9aeec71f1927319d98c2bda17831aa7982f43a3a48bd06018200c10ce6d830fb390e0c3c2d4d6384009698c3e620cb1064482a249cc676630bc1857b46a9e1d1d0bee91a0c11661fab34be5398ea00676638af59fcf42fd566638af69ff4484063340ad31c584cab4644630e9682cb4418276b90fd5829ac116615b30ad585face7621782a231c584c9b460ba1107b85d14198a0ac50af382cdc2fee096f0b77827bc3bde17090f8994a64188a0b85320682d8449d61fef04d787e0c2f06437d2b9c91cf29b47161338d189c3aab4766a32c188830413da1eed0b0988fdce347174505628579c166e17f704b785bbc13de1def0f899f8a2cd4716fd0fc1857ac11661f33380852a8e2c2674fd327e8584cbe461f45046287b9c2a6e1eb90614825942d9609cb045987acc3e661ef30f159c044121269fd0f0457c8e3d724d22b791cec2c2d5a1fab0435822cc1566092b0b9587cd43b694b238af687eac18d608b30f59879ac3c5621810e8e5348e94460c293c915548e2bda79fd0b095148e2b461692bc91c57b42c265e230fc185e0c17a617dd04fe85bf47b2d5e238b09857ac2fd608b30ad985c6c14d609ed0f7685f4c68554a23b8c199d0c3a2a6c2328019f08e2bd679831c475b08e10021fe104088304414220a6704b38279c2fce1d170b8b96f0c1742))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bbb055385a9c10b60a5b059387becd776159d050c8598c2cb20a85047c87f8ad7770c23385552eee3bda65bb0b038781c1a0e085b052d8556c178e75bb8ae38229cac7565bb8600877b43c2650bb0ace8255414321663049a859642d2a1641355d87f0c11f21e530542903ac2bf6155b0fe35aaee1a121fe3059385c9c10b60a5b0f1d85becaa361f3b0ed382a14130a1f790b78962ee14920bad0ea4859d42ba550bb8f0982a5418461e690b2c900ac10b61e3b0bd3974ecaab616dd0b93877f414b61e532a958321c168e0c633b55574ee2b8e1dc7052d8556c2e4e0cfb2fe5514ee3bda1f9b062d8596c3ab6085b052d8796c16b609c7059385f1c3d4e1ec72b1dde8ec2b3a0a952aad5e8ee9ab61e12ad1dc77b43c260ba11cc3827843f360c5b0b2d8256c3ab6085b052d8796c2ab60b5b05dd8271c164e157b0f7d85f1c2cf61ea70bbd87b1cf7b61f8505c28591418ae535b052b5ef6e3bda1e132d6d8579416ca560b0fcc9a76c2cf2425b38ad87b5c447e70db041a9756c14ad79db84598786c555d69db862b831e4c3b60bc52f6d5876e3c12097106429fa82bdb71613057987bcc11661eb30b8d8272cd80a1692ad6dc584c84b658db062b82f1417620909057987bcc11661eb30ef985c6c1396169319af82592b1b716793dad8295ce1b7161304788782415e608b3052585d2c2e361fb90b49874943b461604bdadc77b43c264c53042b9c56ca6b71ed71398888fc106a5d5baaad856749ab740eb0b31937e2aab71e130611879a43fc6595b8b6e8318c3bfa1e52b8adc57b43bda16130f098f304a0b60b4306618a7943a3a1edd0ace98f74152a16dd047e877f43b064e0b0f295096e3cd6156b0eb5822cc3d660bb3057985fcc3b6624b2bc2dc77b42b3a0b6937205216e12a609fd23cd5416e9762589b0f0d82c6c3d6608b305d985fcc3e6615f3125951e6ec936576abdcdcb33c7c6a1e3b0a9d8216c3cb60bbb0b2d82b1c648d5d9baafc975e49b227e9b0f2c85a54152a3f38bccdcc33c11a22cc51f1a878eccdfa085b0f348eb6afd370c010ef6957e4baf24d9104ac9aa6c126a09550aaa89eaad537090723708796c3c5217db239a50a6e2c0e0b07042d82d6c3f3608c7063d90de2c9371ead0fa1938acb137156b0a8d8f3049761709b8400993ac12121609051082dc46e816f1b8bdc88d3a9e371fbb27f58796c2fb61d310a98822443ea2349aa58dc77e4e7d608fb114993daa86370c7b27f582d6c14e20b0727b59cfaaaa371ded0f098231c178e0aa70ace903ac3ca5711b8600834243bda1e13064185d6c3ef6160704438209c536e093505fe825542aaa159d31ee8331c158e1ec7052d8796c16b616bb0a9d87a9c3ab61e530b20829c43f821df939ee85a442a9a0a493ff5c25d43ada1df50be453fae18020bbb063d8216c16b61f9b0583859042aaa0934b9f5c3004fdd60bbb0bdd831ec10b60a5b05ad87e6c3b0e1f5b0fc38571c160e098d05a685b74126a1e750aaa8da7afdd70c0136948596411ca0c190efc87dec19f60afb042d8556c16b61f9b0ec38336c3b8e08470b20826343f8216dd0f3a82d32c9d715ed0579857cc11660bb30f3582c6c3a3a16a33b7c503ae12aa0d03050c8258c3e794f6b8fe69a682eed71fc5244555dae3bda1e13263582e84730e17e10fcd8316c2cb61d5b0bab87b5c10b60a5b0f2d82d6c164e17c70f5387b1c3ca627310f56969ac18ae51310fea959ac18c61fe306119472c2b39566b852b82e1484d675110576569ae2f8a0bb10fc28270c1212688b0469509ae11e20a6d0f048c69415e54c6b8ac687ab4d5960b570bab87b5ca0d60a5705c29c1ae3f8a4f8aa835c7f14bf560c570fc29fd2abf571ded0f09859e4c3967dcb0af282d9411ca560b305582c94a15674d505a1972ac10b61f9b0f1d8231c154e17a72a958794c18c61fe30b938229c14b6155b064382d1c1a0e76ab0b4a82a54bc5576ab8600834242eda09350aaa859043f6209c1052485eb43ada15750afa874cab9571ded0f0982c9c3fc6166306318794c3d4e1e5b056385674e1571e693315542ae634a0a9ab055c784c93ba58c33a6a82d0c965608c705638216c3cb60b270f5388c943fc54b2b8ef69b8ac1362552b042d87dec164e1df90ff1879a4542d552b8ef68784c154e1e53063187f8c2e4e0a5b047d877e43cd216692f15db82c2b396e2ba315938ae3d6617f3063597b72cc57402b0b2c518ae180215ed0ef687bcc16160bab0ab5874743dba0c030ace879a42cb21769060c93f2c116616730ec5900ac10b61f9b0b208790458bd402b8fbd82c9cbf971ef90f8287f8a9f9709730bc5874e4a7961651053685d24571e0aed1d528760aa79708010fb88308414117dcb8ef68784c1776085b046382f1c154e1e5306319ee841846159d04aa9472e1a067ddcb0e5c77b43c266d2905dd8216c118e0aa70f298318cf7420c233cce9b772d59717b935a58597c3f8a4ccb2165c2e143f0a1faf226587cba99977f4b0f9793e2c3f5e44cbbb949b4a47c6a0bbb0fdd8216c3cb61f9b2065c5f6cde697f4b85d88270ccf66654b0f4d85ea43f521eb30fe5826acef656b4b8fe29252cc0225d7926c894de412b259610b5493a84ca964f8b0f175952e176209c333d982de4fb721e9aa4a5c5d7c9c960b850fc285ebc2e5e77291f1a9b12a9c974f8b0bd79dca47c6a6c4b0b9782ec4138667b3054d87a6c11661eb3052582d2ccb416c4b86848784cda520bbb0fdd8216c3cb60aa70bed8201c3ca627310a9885a9417ca1f5137c5c209414914f8b8af6823c489167c8b2c619d35483160ab30f398342c1716164b04b587ee43a3a0ba330c58582415e61ef3045987acc2e960beb0f02820f417ba1d82b0c5c76c458bd418b8400857b410e616f30f65876ac2c121e0904b2876c42f1a0ae1049287884833a09cd05d187472f9170a9b0b4d822cc15661df30f659922e90e60964a245c2ec4cf6616093445ca39c2d35488b8fa187ab49e1672d5054d8e1ec13c55f0b842285e143c5d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16db0f7d854ec3d4e1e59049a854d413ca15e505b282394192a09850642858b42ac608f93a3d8794abbaf1ded0bb6859641776087b063d8216c2ab60b5b04638551c160e159d054a824d43a6a1e550b168548c863576d78ef685db43cd263dd0ace8555413e208c7042d8581c3c8e09350a9a832542c596cd78600834243bda176d058e8255414326017362b824d42c0e1e0705838216c14b60b5b0fcd82b6c3c7616fb0f4385d1c178e551b0f9d831ec81d60c250f2c8596413ca15e505b2859a42c826e5704f882a842de20b6d0524828343fea0bad0a9e82a14d0f61f792e2b5b95e1a121ded0bb687684130a0c8506688758c2a7a08f90fbc8292416da17f505d69715ee3f65514b62bc30041a120c950b4a92c5c10b61f9b056d878ec2df61e870ec38311c2e8e08c705e39546c2c821e8d207583094dd2e1da1066882924175a6d9705b290de4a92e1d63280b8d6eadb2f1ded0bb682614942e0c850a9e82db42fea0875063a9525c3cb2165904f28579411f26716b74bc30041a121ded0bb6827c4154216f105b682924141a1ff505d6854f410ea0c752a4b8796416ca709705425525e2eda087b063d8556c16b6154705839f41ae12f09e50af29dc5c2f760a5b0f9d955f419f236a4bb8bc5964d0f667178fbc8574c3a920ba705ad832ea962f0c010b9d82eec2c0e1e471a5d879642cb2153504f282d9411ca6a170eb19285c13e21ef10ee6859049d620c5b052d8576c3df609870b6882a143fea1f790fda831d43a916a178bb6858b2942f0c010eb1826143df615fb0efd8296c2ab60b5b062d82e1c3db61fc70b23859043d1a1da10f9e9405e17ea17ccb00bd25ec3cb2158d04f28579416ca08e5229d921ec118e0cc705638216c14b61e5b059385f1c3d4e7a3abef3c77b418ae51670f6b82ec4dace09710fb897b9c3c8241e7058e828642cc67cb931fd5079e3bda5ba7237357b9e10021d810f99822cc3f660af313d351b9e9fd634bb042b9769c18021ded0f09859043f360c5b0b2d8256c3ab6085b052d8796c2ab60b5b0b038271c164e1efb0f5385dec3d8e1d351398831e42b3a5b6704ac82d942d0a1de32cad56d9e3bda16130b54833743fc60bc50f919d984f24e1692b6b3c584c2c120af30f79822cc3d661df30b8d8272c2d2652750ac45459e3bda08e338639e29cdf4e0b1d04aa82864894e0c01068497e9cc7f6085b0fcd878ec16f616fb05e39b454aa361641063c87a1481d60cd106428758c1492156505b287d94175a1e592e03832549fd55fa7abd383002df4f0c01225391e9caf4f0b810b4a9bc9a8f4f1ded21d396e9e152a74870ace83064118e085b31fd50e9e9fd669a72ed3c5554183209350f2c8581c16ca085b05bd85becbbf569a78600877b42c821f9b062d8596c12b61d5b042d8296c3cb6155b05ad8581c3df61d270f5385dec3d8e0935063c856743caa1d9d3a6385a142aca0b650fb29161a894f097138dc5e29e15e615f3045982ecc3cd6171b058d8f304976249fd0f715bc9e3bda176d3c138216c2e760bbb0b038791c69761d35049a8215c3caa09550b169689cd24e159d0ece82f14b24e0ca33c93c31b4d6195927a1438584ad24f1613066385b1c14b6155b0f7d8749c2ef60c790b429d31c16c60ac30ee98a48cb1355a278600834243c26156505b285a94154a772904ac965643ca60a4905e0857042b5a1d48bc13c2dec2df608c70a9382a9c18f269c727e3828643cb20b65064253f1e3bda1e130ace8767412d2095905b285a14178a1f233a63879542ac609350f298781c3bfa0a5b0ae385b7416867c5505d89b7ead38f1ded0f0985db42f76087b063d8296c2ab60b5b0ed38551c160e1d35049a8795412aa162d0ace87674e98e16850ab287d942d4a1e530b119fe82e98f16130f9182d8c3ba616931ecb85c6c197a79dab863c77b42c261de50bb28339413ca64870bb4828642fd20c192cac8215ce90e45873e238216c14760b7b0b7d8231c2a4e0c790ace8767412d229e504ac85eec18f60a5b05ad8571c160e09350aca87954ab0e16850f9182d8cebf61dd305a185a4c7b2e16dd0b8d832f411fa08b30af58760af88f0c010ef68584c3c260c8305dd8581c110e082704ac824d412d215c10f2a85674198e16c7052d8556c2c761efb0e9385dec18f255870b4282d8c3ba61e930b4982ff42e361775045982ab43f56309b05765561e1a1209c90ef85161e18021ded0b098784c2eda4feb0b20825643f36085b0f5d8581c3c8e15a705b4874d4126a1d9d066e879542c5a7fa10f298774c850f16931ecb85c6c197a16a33ced5d21e180251fb0ef65921e18020d090bb6879641776087b063d8216c2ab60b5b0fcd828ec16f616fb16c38551c160e0c79064282724ba0e0c950b4a859042aaa09f13e83c58b42a695d07860093fac3a6a0b8105e6877c2ca0f4e070ac485ec43e4a1d7922d8831a43a3951078b098328c2d4616931ecb87af4ea794e0784008584c2dc61e1b045987ccc3be6080b0ad585c6c3b0215890b4987c94621d5c078600877b43c26176d0fcd82dec3d0e17470a9382a9c2c820c7905b68794c2aaa0c190f2c87a142f764feb05b18296c152a153d04938769c164617f5043a8574ac7f71ebb05dd82da42cb15dfb863c83212dbf71e1b22708246aebf715ed0b718786c11661e6b0bb58f3042c7a1d1cb8fdc29d43a9151fb8b4a82a5450a141fb8600834242c261e1338ba87e14170a0c57052b856342e9a497b1a5d9b4a413ca15e505b2823948a76487b04638331c158e085b052d8796c2eb6173b0b038221c3a8e0b270ad385b6c3df61f470be387e9c2a761ea73d1d965ec3f861e530ee98318c2d26687b064d82e6418320bb30b2087fcc2d2a76ab0fe085a4469e9597b860085db48cf5497b8ef682eec2f76087b3ee58216c14b6155b0b998231c178e0aa73add519ee3fc65cab0631961ec2cb263dd0aaa824d4e8f60c85055085bc416da457cba3dc34243ef208850ed083344b175587b85cc900aad0f73b2f0b2c521ee3bda) (ReplayFast.packedGroup 6 0xbaf275082cbc124a0bb105e28841cca9616cb2f6d822cc1212160904b985e2c2e360a210eb885a4c2ca216031f6d53c7ec23e16b7107b99c7e711e471fb6058ec2c6a9e2c3f0fd5821ac11660ab304b9877cc101615ab0f7585c6c1336169b0ac49d2cc8f661fc53c5a5247ea23e0a5eb88fd847c14bd511f86869847e9c3e6e1ea08fc297c2b3e7f550ecf5b87e1a1a45e2a70fd778c66cd761f846a9f82c2c1a1e0d048682c34ee160c2927f75c87ed1ba1692a90fc20042c063c9b3952854842ca16c1f8af68584cedf23cc104f19407c2d2608a305e98747418ba1d82a80fc57b42c2617430aa9874742fba1d82a7f7dd1bc117a157d053e8e184e17208c7066382b1c10b60a5b0f2d82eec2af61efb0e93854ec2cf66c6f0f6b85914cede0c5737b79bbba93df0965046c878e2a3df1ee30f0d822cc13363e930b195bbbe2e9a0c013fb78774c19460b630f718786c2a3608b30f598292c2e961e6b04cd82fac3f72776f052b8756481de08572b05832942fd2085904c282ce4154263dca077c5c949eb97f6f8b0997dbeea7a1692b7b7dedbc2c254f6f8f5697b72eedf08f1170b88692cedf161325b79edbe12265b6f84fe9ddaad6df0bb137e752dbe2c267e6f04d187b8c3c3608b304b9877cc101615ab0f7585c6c133616930636874948b6216330b018562482df0af138595f9be2bda16130b619d4f4a20e09e30b498786c12360c6d045982acc3be60a4b0f358266c3a96087932835b1be2f723e35341e5d1be90b6682f0bdc85f84a35e7b9b24d782f3c859653af05e295ebc2c260bb1239785a4caa5e7926abd7c584c124a21070b65822cc2e3616930ed19e49aa75f1f2f226587ebc124a79aeaed7c2eec3f76085b0f2d87e6c3c7617db25d95e6be2c2608f139179c36a935f0c012ecd877b2a35f165f235797abc3f0a172eaf57d3abc170a17aea757c3004ee526d291f1a972ba8d5f0c013b1785ebcee523e3531028773c915e172f3694972be17761fbb278d8216c3cb61f9b0bed874c42a621dc12958522be178a16133d979e49c2d26171b064d822cc176616cb0ff98fd9412c9472fa99782002f65f08010b0982ec4aa5e16932997c5c6c11367661045987acc2f520af30b598f3aaaa5f15ed0b0987f4c2b4609650b6587b2c11660ab30525879ac3a9608790e8e8570c2af1762fbde78584c2e5e70db04789e66c3b9e09253917da63c3b4616930b8d87c6c113608b3055987acc15e67a8f0fa58792c3f7241fcb417c2d5c2eae5a3b20fd953dc14ae62cf3de78315adf9f16c33c539626c2c121eb30eb88f052f79f5ecf2de7c20042bda1613047894b3c15e61ef3045987acc3be6080b0ba5820ac2b56171b04e585a4c3a4a0c6d27ce95ecc2b9a1521051e85952bd9f16130ed185a4c2e3608b3057994b3a8d9f1ded04aa855542b3a748714528231aa59f0bb119d358b3e100216130b3c98a3c2b1a174d04789c36cf69e1da30b4985c6c3e36089b064d822cc15661eb305d99ea3c3e961e4b0ff995d3e2c421fb9243983012f69f438f0600877b42eda08f1386d9a63c10ae444f04aa85554c7ba59593a43825646082273127f582eec2f762e3f042d8296c14f6097b05bd8231c2a4e08fb064382d1c3ab20a790ace8308c3fc61ef90afc87d8c2aca0c250412827042e0608b90bd69913e3bea1574a227c30043bda638f05dd831ec10b60b5b0fcd828ec12f608c70583824d42d2a0a950b20856743fd20ad105819b45419721ea505f858e3edb1e0958a1c7d582c11e2698f386d5b63e11e270db34c78215cac16728f0f2c87fa4c7b9698f840082494ad1e08b33d479bd543c4208cb184d82ecc2f5615ccab47c292c2e961fb90b025ea3e3f660af30570876c4674d728f842b9582c77b5628f8f6b85d34ee1d7c8f8f719dbe43d7a1e8304b5855ac7b2e0ab30f598566c2fe642b90b195c23e2c260aa30f5185a4c7b2e089b066187accb135770f8ef68268c2b1a7cf721079f83cca1e1e6931ee85674118e085b05dd879643fd2085704929383c93ed650f8600877b412b20bbb042d8231c2b3a0a9527f582e04ac1d7e0fab059403c124a4e0f865e95bdc3dc5560f8bb6856ec574a087b063d8556c16b615470583858b43a69420f8ef687b74163a095529fb9403c12b20bbb063d8216c16b6600f058385a541269500fa4fb9582ac01f0c010fcd82dec2c820a790b0c859642f760a5b047d8249c85ee16f90afc830943a4553f78f09859a493ee08572b0582c0c10321e5905dd8216c2a4e38af3a1a824cc2ec549f7849295bdcedf21ee304b587af43d060ab31ecb8566c8bf956f78b098786c2a3608b30f59879ac2e36099b05f58f304b1b942f784d88ce9af9ef15f3327582ecc3d7a0b1b0f71553de3bda176d05fc9f79cd9ae4b370bb485fa4183208573a4398f74c36e1ed72abb82eec10f60c7b27f58216c2ab60b5b04638551c160e159d049a874d43caa162d05388548ce7d555778600877b4da5209e50af282d9411ca4a77049a8581c10b61f9b0463859042b3a1e410ece8a794a20e5927343b831b49c0d4a778600877b42b2a1e5527db8216c3f3608c70b20856743c821d9d14f29441cebf66877ac93831b42e4a163304cd9c26c1166084d0fd582bb29f6f0c010ef687dec2c0e1e470ad3874d4d42e4db70ace9c46c3d8e092305ad877e43ab64060a6dbc30043c261d9d0a919649c96367fa10ee9829c43ca665350b20586de18020d090f098320c2eda497b36948563413ca15e505b2823948a76487b0b208231c198e0ac7042d8296c3cb6175b0fbd8581c110e1d470413961ecd77616bb0fd3854ec3d4e09350e9a8778c3f861e533b5582ff4e7ba1fc10b48829242f5a7feaa59bd28dc92f634bb0f2c859642b1a09e50af282d9411ca63dd229d921ec2aaa174d04638331c158e085b052d8796c2e76160705938569c2db61efb0fa3854ec2a6a597b0ef19a1ea946f1ded0f0985db4bbae1e6931ee9db5c2b3a155504638331c158e085b052d8796c2e760bbb0b038791c2b4e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb1048466b06100271df61a08260412eed0c13b0f6cb063cce09d761a064b062fce08b761a068b061002b0c1040885a24192e16010580bb3061852164530bea3a0499be0cbd0f5e8f304a372156b043382b843d6617b921398226c816a0bb11ef58785c97f208e6d860dc77cfc15d0c18ac285514146e0c293c5393bf301831717053bb0d037e8316130a96874b42e1e1d1f0b8f8277c3bbee7410f2f824354e81e741eda0a9d0619da1fab0459879ad76833cc13a7e76d063c1a0b0d0faf87d5c2f724bf90457830a415da0c6b0f5985b0cb135c341b8ef830a5c4824b3edea0c7eac10d60c6b0535859ac11660ab30f59856cc176609730ef985e2c2e96082b049587cac2b56171b04cd82e2c18e61ef30f1582bac2a3608f30ee5821b4dcc9c1418fd5821ac18d60a6b0b35822cc15661eb30ad982ecc12e61df30bc585d2c1056092b0f95856ac2e36099b1f4982e2c18e61ef30f1582bac2a3608f30ee59b9932483160339527890610020c010af6877b42c1a1e0d048682c358f0217e50ff282854113e0a9f04ab8587c123e67e10bdc9aa6c97f255f92ebc976bc935e1d2f1bad856143dca3ca10eed85f6c10b61e5b056d8251cc9f21e55049a85a54152a16c305d8859042b3a1e4d05a8858643b42e1810f5571e069eeafb80c3c0c5ee4935dfb818400830042bda1ded0b22a06042a521729040787a3c172e1e0f068799f842f7249af354d92fe4bb5e55f92ebc87b942dee375b1e508776c2fb6085b0f2d8251cc9f21e55049a85a54152a16c305d8859042b3a1d7905a8858643a966d1570c0c2acc12e216f30b046060699be9e80ff40c5b2c1396d6810ae567a06c936bb014c40aaa0575018e818fd5831ac14d6d681845987acc2b661e6b0b8d8546c2fd66c1edd40c584cfede21a50fe99e76b550316130f9285b243e9216930b8d8226c11661eb3057987eacb13616096e40c213415d99c81840085b0cf14e0bb1185f8278c2c121e1b048d8288411660ab305708292c3a961d413d5c662062c265f6f0af6a0204434a08b30f0d8278c3dc60cc304518c8543a3980818af6825b5f60208b30405879ac133645b10e8e8330c13c6505b058db7404176615f305b885823f6031e1b3adf6ec063d060cbd0f5e8f3047b2e096b0ab582acc3d66159b0bf9856243e4a096d2883858cbfa03080105a082253ba0308010ed887fc4e26a0ae0e680c55143c8a1e2efa80f6404c936708f35b78aabc3c3608b3052585d2c3f72776eec80c584c197a3cc10f35855ac11661eb30fd58786c2fe6089b27b785a4ce11e1d253e476f80618021ded0ec787a7c3fde0b770fef87a5c133e0a3f0f1f9d87c2b0a16e50f72855143c8a1eaf0b37830a41762e8010b0687834121a0b0d0f6f85d7c3dae4d912afc975e4d5363e813bf08dd6c17b617db052d8796c13760947327c87954126a1695054a859042b3a161905b482963d0035733400087ab42f8a09c304f68c19c12ca086b0ffc82acc782d8001bd9a90ad42b115fffa49f9077ca3be79df38ef9effc3b1e7ddebdffc57b483fe08bd255c876f4197a1ebd050787e7c18be0a1f2a5f874743cd6096b0ab5822cc15661eb30b658566c2fe6089b261f507febe7e0a0f0fcf8317c143e0c1f2a5f92a742b3e74fd0b0687834161a6add0ecf85ee49b2255f92ebc859142bda1613287f857ac17d608b30f59879ac2e36151b345a543fe2c264f7f048987ab43e8672d504f153dfef6fe15450f2282cbcd6de0baebdbfc20042bda1ded31df972fcb57e6a7f0f0d8246c2a3608b3055987acc13161e6b0f3982e2c16d609cb0e8e9ff7c3b3a16fd0661856743b06093d0b01821642ab216a90aec8757411821f10b53fc77b42c2609e30f71970fc2d860cc32a9182a8c3fa61e6b04b582cbc3b060baf045982acc4e7a16cb0f8587e2c12ca08d93a5e8573c2fd20ca5042c879a42cd2159d11c0878f410b632af0eed9bc6ac77f15ed0ef687b7417da159d2adf9d6fea20e1ee2aadfc77b42c261e1b0a8d822cc3d661df30b8d8266c139616933fef87ff41146175d28f79b77c10b21d2529908573ab57f15ed0b8d8226c11661eb30f0d855ac82fa09e2ae5fc584c2d263d9733be85c6aa97f16651972877cc2fe61ff3045987acc176615eb0f0d855ac19365c3eaf9fc3434e67e4b3f3b9fc28a418ca32e50ef9822cc2ce61d8b1d2f52cfefeca315eb99fc584ca1be45450614828ac3c5608b30f5985c6c18d60beb04f687bb43f060b53373e524fe2bda16130f0e8247410860c4305218590c11260c93044b879dc2d3e0c3f060e82c4c2c7e085f0686876f4d9a24b330671570fe141e0c1f360f530fe981a1e0d04869ab743d061d9f0acf85ee4abf24d912ebc9ff7c2b0a67debfefcc91cb2c243790ae782ebcae6a0b2eb3efc584c2a8a1e45059782ebcc7be16930be29922ac7bf0aa30e929977afbbf0a5f06869eb7adbbf16130b498a7942e4a65df8b19825b46a8179df8b878747c173e50df0fef5c77e12de7332a8efc20043d0276dea0efc200415021681040b9437c3d2d76df8400826042d6e50df05bb5eb7e3d3e711ead6fc77cc2fe61ff3045987acc176615eb0f0d855ac19366c1ea66fc7ecc18e60a73045987acc2b661e6b0b8d82face1bf1d1b360f5437e1a1a7a92b06fd767c1742511f052f85adc1852679f0f0682434d5ba17b9208f8b2fc3f36165b042d8796c3c8e1ea713989317adabf0d090ef68778c1846465f0ace944d42ada0d030f9e85f343a660a190ee4857c2fcbf1f8505e282ec412125edb04fe87ab4b4d5465f86848784c3ca60bc30b6987f0cf0b6513505f2856943b920bc90be65317e2e9a176d0ac6828b4447e3459059787c8c79761f8505d79d444a59e5bcf057987ab4116658a10ef98d502cf3f176d107b822f49e42158d35998755c597e1f9b042d8791cc3b15d9fb2cf828a4161a611f0b5b9accacb3f0c29248f820042c264f1f0f06824341a1a6add0ecf8567c2f725d7921c193644c022411f0ae78796412b2596121bc85da42d52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5918ef6824d43fea0a9504c38f95c2b398591860082f542aaa09753ed085903d3230c0168c8830342aaa098736d885903a32309350bfa82a542d2a1e8704c38216c14b61ebb05dd8316c198e095921bc82da3ed231ded3a438567416a20cc7052d915f38d231ded06419ccd42b39ba91a14d90d8559220caef548c30a5d122160d0f0682434161a08df04af8235c2f721eb95e7090a6ce8e64361065787f3d5923086f275082f1411e252cf224597b6b292316130fd5ae28411661da50fe2879ac2e36099b2c6e7a2476e22388f7b888ec2c6a9e1fab0435822cc156609730ef98202c2b561eeb0b8d8266c2d361eb96788c83dce9661588fb88c56e4d665b711bf3ebac458e2217a50532ba0838e2325a71c5d82a0c14d615b30bf598fe3d6231eb916a98e23c10d644f3055987ab42d3654d4f188cb0dc3a39a3118436969cc76161fab0459856acb9662b8f11ed6b4478a22092d0e8b87edc3e1e16ef058f82f7ddc42083ee288c584da24281110a96874b42a2e17b70b878747c169e1fdf04dc82ef4148ae1118614be284654a0aecc088ed8443dce15370efb879bc189e1fef04dc82ef4148a4cb8db08f13843b1e1e9f0b1f82ddc3d2e099f051f85ddc159e09b90614915854421ca118ef985fcc11661eb30ab5857ac153668dcd108e2b857822175f0486a73837823ac110f6b82c3452ae1eecd608c7b4548221edf0f06a504368230a5f16ab96c3328233f5f1fad883db48231f7558088fd6df0231e6b0ab5875ac11661eb305d982bcc2fe61db33cdc6c047f1421eb30bf98272c18d6089b0576a2f842eca09e51f1a824ec3a760a5b0aad855ec3cf61d5979f082594f71a64ad0b178234411724a610bfe85da4b3720cd90f4c62f8767c2f3e1a49e8584b67c3ede171f0992b42c5de3e1868482ee4ce6a1ddb042d878ec14920b4941707b78618020a912f3c992b49af209650b17be28415da0bc505dc99cd43d660aad0f57975e43bb60bdb0eb985fcc1416085b052d856243e7636a50fd88590410421e513b8e859bc194a2380d770c784c3bb60bdb042d8296c154e1f3b0f2982eb46d49c6e18b0985b2c3b9608b305d985c6c2cd616936570c7ab415d98ae18536bf38505c1b2e185dc82344ce6a629d0eed87564fb6182e1910abe283f9c332151fad6f3862a6a3441236767386dbaa3f5b0b5e856f43cd6156b045987acc3f5617f33e9e69386c41a20f6e270c57b42c26e7610f0e8310c14861643044b879dc183a08cf04dc82ef4148a0ae30f0d822cc3be6082b0ad58cb94b3ea47d1046a8783446820a6d0f6682b3419e21654f3b0c20042bdae9610ff282054142a0be70f9b8593c177a0a4551b062d863fe608b305d98786c1936f7c0f1b0c2d44b361a361eeb087d0c3d5a09e33eea83133bac3161372b085a4c3e360c9b055982ecc3b561ff3253a85623cac30ca306368b73c445e1ee2fcb0cfa04469e17653398824ebd2c308010af6bb9842a521d290fbb826e4177a0a45219e8322c3d1608b30ad985c6c3a36f7c0f730c20056b42081106088284414ce17e70b8b8325c16ce41df04dc82ef4148a74fd0b0687834121a0b0d0f0b8285c10ce0c294740b02854542158d5e306098618060ce9049c6f1862bda16135230857ac17d608b30f59879ac2e36151b2c4d9c2d4555da4618b09ae684ea7aeba17be08786c1166178b0f3585dac1336f5a11e4d8328c18da1f67057682ee4c0226a9b0af6877b5b7421d1d0f6e916c43ffa159d0ed282a543db233d70aca82b342c7a1d8d044c82423b74315a90b7e85763d74316130bb685d34ea7a162d7be08791c128e1e1b042d8796c11661e3b0bed879ac13363e35259a87d9c81def5a1adb785a4b6b4308015b5085cc43e620cb10beb82ef4148afea0dcd0c56ac3b5608b30559aea83534315ed05f587acc2d16151b0ecc8566413c61ee304ae830f46d2dfea18b09898bcea7a16937be087ab43e863017048d7da8618521608db50e50842c8a1eb92edea3a04b5bea2a17c10baa8375431e1b04b587c6cd83deaa18b0985624ea7a0b7105368582415da1d8d0f569775345430af30f79857cc11661eb305d9879ac2e360beb4250732863e6608b30af5ad2863e661db3045982ecc3c361d6b360f6128616366c1efc50c5accd171b8a18b0987eac10d60a6b045982acc2b661e6b0b8d8266c2d3617eb20779c87b81431d8b6d9082e2bfe430ce906018929486b99f21846897c73de438e812d6f8783586418f218f0987b4c19a60be4eb90c322c3d1608b30ad9879ac2e3670defd90e3a04b5bec320ed90c22cc15661e6b0b8d877ac12366c1ef990c2ab43f5a0aece990c77b4190a1685059e87463864308013a9ebdf043c361d1b0459856cc3e660973040585c2c2b561eeb04cd87a2d62420c6d0651856243e4a163322d88c43c2c061d8120b782fa47bcdb121fb108584ba2431f195c1082cc414ce1dd7059b832dc10ee15770bbbbb8863d7294210b2296b7d6c41f621a7b785a4b6c43b42163e087834c936bb01431071886194aac20c310c584ca20e753d3e7b87b8c2d261e1b0a8d831b411661eb30f99825cc10161e6b04cd8869417d624b32077aaa0416e26a9cd610cd2ec2fd20bbb134d83213684315b9058693593284316650f3296b7c65c9c421fa80a7205f043649b5d806e0863d72ddc0ec10c2ec45cee33a6f410ca2ec3f560c6b045987acc3e661df3040587bcc93f208010436bbf043b021db1297c85823df8308010510830843d921588fbe0c584c3dc609e30651929f3cf831df30ba588c9b8f8374fd1e608d1ac2ad63f5f0f5985fcc1136207ee5e0d437c18bd8bc18efb87fbca1be0b6ee9e0cd1fc8bc593c18f0d8546c11661eb30635827b4ec8a1eeceee0c57b42c265fff046aba70418860a4304498324c112e1e770b1f859142dc61e1b0459877cc9aea1588f4e0c20057c02bf414060a4b0565829ac10b4085a24192e16010580a8b042c1a1e0d048682c343c2e0a17043399f842f7249af25fc8561411ce0c293c539337c15c2) (ReplayFast.packedGroup 6 0x1769064c87da42c661e090ed787c8c12e2a2097cb08579416ca09850b7d87bec10b60a5b059385a9c9bf1a2098eed8216c3c764fa11f1a82a455dc19c09868482d25e0121ddb05ed8216c14b61e3b0f9d8f8d41492309b05b8969d4152208b3057987eaded420aed04d8939e3e01316136004b40262d261f1b0559876ac94e9c0098f098774c12dadbf10f1d82cec10b60b5b05938269c4e621e530fe187f8c16e216cd0f9182eac2c661eb30ecd76fc618020d091f1a829241522163105a8969d4116616ab0fd58206c15da1dc305568793413621d4946f885cec2d2a37d2c6f8c75243e7608bb052d8556c3c0e168762f8d913c126985f18af6be7c7f0221d1cdcf8c20042bda15290e9482ca43e02a4f1062295f84c00a09830f41bbbc4116609730bc5878e412720b250b287bbc62ce61d8b35bc73bc6100215ed045e821f4548208c7066382b1c2d8e085b052d8796c2ab61ddb0b9d87dec2c0e15a70edd87bec130e16270fd3854ec3d4e177b1398a23c42a521d290594877dc3c1e0b9706879804417720cf72bf0a93c62c260c8b0545822cc1566178b0b8d82e2c799e92410b49623c62c26d8715db887d14118a0ac50a9b87dbc2cae0cef3008830a4188a0bb91ddd893142d9e16cb04e5833a411661eb318b887ccc2d1609a91a9d6edc61002e6710b9887cc42e020b090edb8565c55364b35061483114106ec371fb5082bcc2de61ef3045982acc3d6609730f3585c6c2d3609cb05f5859450ae21da5346e97b6b0ae315ed0b0982595fe421fc525ae7a5c702e21588d4b8c30041a120b4905368292415da0a910556858c568e25c3cc0b8c584c3be60bf30bf987fcc11660ab30f5982ecc2bd6159b0ab58326cb1b9e6718614831150ce1c671a46e8760b0ce316137c5087acc3ae617f3050582b2c13960c6b044d9ee34c95a9c7104b287f142d26158904b6af1c616e2dc71dc3887b2338e348730b09bcf8415da0a330b648229368e30b5121d8751c62c261fc50b498562412da1d713b8eae1c68c6a736cec38c20042bda1fe5040a828543e6e1e6f0680822043fda0a1d0b0f8255c123e3e35138d92cd418520c4505b282394139efeb10e97a2ec417f209250fb4823c4911a08b305798322c674e57e104d885aa44c018bb18ed7b0ec4b4ea08b30b65857adb3620964e1d8c7f14f4ea0d090b0985aac2bd6081b0ee1831343c9a0aad04d893574b87a169305488326c14920bb305a48ee2bb3631613059285c942b120bf30ff982acc17661dab0b0d8326c55ae16930fd696573fd630c010b3c82f143d520c795158876bdcd6217e30b4282a143d421d18f358c584c19060bb132a59d984bdb616937b508774c12e2088369908555416a23a8d19eb831d42c61a2b1849287da412ca57e15e58cc5941395dcb18b09854b43a5a15170bdb85c3c3a3e15df05a7826e4188a0c296258f844415da25a513d26e2c62c261f1905a2855f5b8a2e6d14898854b43a5a0b2d0b9682a4c2a2e17b70b878747c2bbe1713579887ae5ae61af318b0687834161a1f5f43c087d5bae630ced0fd5821ac18d60a6b045982acc3d6615b30f99856ac14361eab0f79823cc2fd60c295498a34c43eae0c8d24d79ee6c3ebe17cf0f0182e0c2f062ff71d95634c610023213345087744ad420b853c38915cc159a1ecd0e90820243b0208c105266a4c6100217b90edc87d5c2f9e32132dc8644c61002161348e8b30c4157217b90edcaa8c410220c11050885a24112e08670fb3828a4917a0b730bb9822cc1566178b0b8d82e2d34633c9b279a85a4b5463733378e8828a5386208010af6b5b442a520b2904eba08c6711e245f1d859ed1582819c318af6824743cee5354e618c57b5d7a21ed10646976bc935e7b9b0f2c85da50062a031061487ae5e06217ed060e91f45f5a20adef818e7b4573a235d304eb8e23d7a81a031b8ef85ae42d9d8031840082a042d020c11050885844112ebed10fb387ae43c0609390bc587e2c189608b3055982ecc2bd6096b05558da6bd7a3d3d10b448225c10ce0a290adc9710ba7a315ed0f5c9cccde3a20a2946e8879dc2fda0c1d23e887ef419d673510575637462bdab9d104eb820742c3a308f2b3a87ef47616358f60a06e746100215ed3f05820543e6e0d014d288ec2be3a30ad705cb8255cfc1591d18b0687834161af6d15f6887ae53da1bed18433a1e043c2d9ed1b999b3b450f02dd50e768c343c123e761efb68c2b5d0f020adeeb68df82c3e6e75b4f368f6b4413121ee70f5c9c77bf5a31fbd127382babb5a316137a68854b43a5a172d0b878577c3cbe090d061485bb410d60a6b0559856cc2e5617eb0f5c857f478825da129059dae3e9a315ed0b09ba34414861643044b879dc3abe090d061485ab4d02239a4f468c30a4100215ed49a887b443d72b351054085a04102216110b0082c04142e090d0b569b75470a23deb04ee857743f56086b0635877747b5608b3055987acc18da15ab04cd85cac18e61ef30566bb54446bdb3518400a0d442bd993518f5c820042bda925141a8f9545eaa208153b0f7754612ae0b973b0f7b546176a0ae105d282e341211f5518400b9544ec3e0d014328795462bda09d7040e858743c1e090d118d8c23d2782245f31da87eac18d60a6b045987acc2b6609730ef985e2c2e96082b049587cac2b56171b04cd831cc3de61e2b0575823ccdcca1fbd11478c26b0ca3761f0b0f8243470a29a519483820042bda761f050a87cdc11024a753e02649461002081106088285c10ce090d305e82743b8a30d090f09824b43e5a08ad06568745c3f6e1f0f0b7782c7c17be1d930429baa4418521eb94428ba146611e20f77b8891c7b10a3160d0f0682434161a08df04af8235c2f720c010ef6a4e443f9eba917dc8824d5a3220a950b4abda443a7a1e5905dd8216c3f361e873a9a7ee4617aa09556348bce44192209690aba979f412b1f3918ef6a36450b21d391a3058584b27231ded18679d1cc11a21e310648ba6441606b59105eaa16458d228d91a7f587d7412b1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab054d82bb4cbe60a6d11ed9578c17ba0bf30559855cc3f1698e90e9c82e95ed42fe695f34663a6a7961650f474c2ec43b62a0e90459859cc12161d8b054d997ccc315a0e9840087ccc3be6080b0ec0856243ee20c512e466bda62bda309b057687eac10d608b30559877cc3cd6d39149b4879cc171615890e8e876c43e220b2505b8a25a410ba086505ec64da62bda16130f3585c6da72216930e8e831b4b966284705766b5a62c261e130b8d8266c2d261dd30636858cc3ca61f233afc615a732d20aed5cb4c29ac4a729490ccb4c29b4abc6309b64b4c7f15942189698fd5831acea2208b30f598202c18e61ef36e80bda83fcd308cd3f2e6f9a63f8a09fd33d99630c3d5a618b0484bf4041499b6698af68584c1372ec690f0e824741486164306498225c3cee0c290622b29a68af2234105368f61c2b561dab045982acc15e60cb33cdc7f1a6188a4579340888d0338d34d791c287b1a77952cc68d634ca1fc4f49cc698400857b5935215810a94874a416521e6704eb877dc3e02161d3b9f83114f84657335034b41a43da21f612082741a6172e97a91337b01a340d34d310f4c701a612e61df3040585e2c7366086b063582acc3d661e7305c585a2d87521698cbd4c584c2bfa3851393a82e0c3f56086b045982acc3be6082b0ad585c6c171615890b2a9ed142d260bd3228270ea618021e0f06468e97dcf826b790ed2827dc11fa0a8324f7b0f2419ee0991231a82ee4194a1f756324854c43bb679e1042d82e044701c9a98622830a583521ee70a9b879bc777638652c6a706a6100215ed575482054142a0be70f9b8b67b5d530801160e8e00da5524efd52708204418220a11245ea34a410ce35d31c2887d9c3c2e0a1705dc82234c0222a41785474aa615e61ef3045987acc3cd6171b05f58ffb3795308010b0687834121a0b0d4b14832041502168104088304414221689050b8219c3c2ef0a915209804417721f670622830a51a51f0a986848584c3c260c290622a34a43ece0bb9046898044d536ad290f12855942eca09a5065287a94ce6a0ae70eed82f6c11e2085b052d878ec154e1f3b05248794c1522095305d687524136233a7057987bcc11661eb30b8d8272c2d2621070ed195a3b5a531ded56a48784b1a5316136c94879ac12d6156b045982acc3d661d8b0fc58226d3461d9298b0989e95fc521da50b92b04a413fa16fd0b498f65c3e3620794130704a63bb22ce163387f8a62bdaff210e8eb6e843b160b8b045982acc2e361ecb0ef5a15c32c5316136778a08a43e8a08c50a9b877dc3cde0c29062282595945316cb04e5822cc3d661e6b13d2be283c4531d350a9a82a548d9d822984008584d04920c290622bff243d0209810b9887cc419621e01277e82bcc2de608b305598262c2b56171b0f3982e2c2f961eab0aac87c45b7422aef044a829343eda1ead229187b33ff9308010af6877b43c26db4952e4854a43a520b290f808783c1a1e0cf7046882ee4c0226a9b4de4878955a919bc9dee4980143d3209837778822cc12e61df30405879444532c3c98fe2856246136229adee4c584c19160a8b0b45822cc15661eb30b8d82e2cf68a16930636be3234b9385c90b0fbad230b93d9c9048fbad237393e7495ea476726100215ed0ef68784d51921fe5040a828541a0208810ff682874139e0bb9046898044d536d5097b648789502928d49138d7db262c2609650ee282f143f8a1d2f184d969d411660c8b0b558206c3b861e4d04d8be3243d66088b05d5929d42d9a5b5d047887fc42d260be90ed78774c2d320ca5632485aa44e36b2e10eed82f6c1606085b052d962c4c761f8c98eb985fcc14161e51114d85623519380c97c0889e94f71a5e797c5087acc3ae617f30505af52301931da573a48260c4f4a1e6b0ab5822cc3d6616730ec58562c2ab2a24904ec79d269af2f8a10f5985fcc1596089b4e3876d26172e095775a4dee349af2f81113d2be2843d661d730bf98282c159609cb044da71c57a9309650fe2856246136bc70d6a4e0524966a8d49d970999743bb60bdb0fed85c0c1606085b052d8556c2b3a0aa711c08321c180e0a9513988794c1922093505f2a3c842bea09d305ba605263bda3e350b14878ec12761d3b042d8296c2ab61ddb0abd879ec3c621d5924ce8fc938c933e350b14878ec12761d3b042d8296c2ab61ddb0abd879ec3c621d591f928786494c1a2498eec826a43e218249dcf8a6a251892159704abb312418cacd88e624c3114c9598c498400857b42c260c290622a0e243fca0815050a87cdc1a0208810ff68587c123eaf890ed282c942e4a5b5d0b49827f47eca1df30459859cc3b1615eb0ec187c4471e9af89c7c4b542412c98f898b0987714178a1fc50e97b8e242b12240105f987fcc11660ab305d9857ac2ae61f8b064d85a4c2c06521f046c8760bc71316134e048580da0118389b25682c24100264ad0b9887cc42e02c370e6c4c7e9465caca1140b86d6262bca1de51e50656262bda16130ef985fcc3fe608b30f5982ecc1536156b064d87474cbe61692f8c4c2a9c3d4e09a7042d8796c16b6173b0b2d82cec7c6aa970ef44c77b43bb617db042d8796c118e0aa7048387c9c2b3a2731054a8308c3fc609350f91856542c799a8984c187a0c2d7a15bd0af6830a4188ac2895e448abbc12aef9f0e144c57b42c3e09b77cf86f226100215ed1577a17c43fca0815050a834041102091f4a84b542412ca0925059285c943b5e16130f09890042b1208b30bf987fcc2ce60af30ec58552c15361eb305d987c443c960c9b05ec979d42d2616a9054c874bc12a61ead046982424168609b169848216c3c760aa7718489cc43ca617db06318796c3e4e1fe2e984c7dec8742743cf184c784c7c6a234f3a1e8579411ca085b0efc82a9c11f61e53052d8318c2e4e1fe2ea84de9d42d9595098b098784c3b8a1da505e287f143a5e9c090ac48900417e61ff3045982acc17660af30b558206c2ae61f8b0acd8326c3b8616510b49831343c9a1d390ee987db41362) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010af68584cc1be1fe5040a83054142a0d01044082874183eefb9eddc9151414561e2b045987acc2e360c6b05f587bb413da1f830bc1820cc4855dbb9845e989d3377308d55c587aee6100215ed0ac0824a42a521d2905948559c13ae1dd761dcc2fdc101e1f0f0547b76e63d1ee9b9411887ddb5b733cbb1a2c736e771620a0ec6dcc58343c1a090d068682c341a1e1e0f050782e5df37317e13bf0ab444168a8780f4dcc7c641372c6b906868283d3d720ba106229801419161e8b0459856cc3be609f3290267ae75a2208e35b34856143a8a09450b7b827dca59e0af30459b9f038d7345f506228283d40d20bbd0ec7a2ae4174277f9300262ae76cd21d4504a285bddb04209f6f15cc584d1972c4b90a96874b42a2e17b70e8f8577c169e09b96258632e63dce15370f37857bc189e09b965148eeeb897308010af6a42e4102a0a1505f387cdc1a0208810e97876bca59ed0b9bd3a82bcb2173e7390adc82c359e729f390f3b8233c3ec24ef8cf9cd35942faed2a9277e73ce616ce48bd057387d843ee608f112e179ce7727209b90af68584d56720a430b218225c3ceeca68d59ce4ce50a7208e7057394b3c11e28938c99cc20042c2617310f98822c419620a37277e878dc15e616f3045982acc2b56171b0ea58f6ec2d260c6d0ed187b330a73f81113d29ca73727308cf0fc78213c11e21eb92967a24e615e61ef3045987acc2e3609cb509cc584c891664b4c09cf72c56cd2164f0fbb82d9c2fae0c4f0467830a550722c133e11bdc446a9e3b0b0fd5821ac11660ab304b9877cc1016092b0f95856ac3dd6171b04cd85a6db87217a505329578c14da0b7144b4770e6100220f73e0585cd59e2246730ac4821b47b1e1ead05b888f6d46223f1b0ed8821943b4a1d8177e08d65b5073160d0f0682434161a1d4f0aa787e5c10020d090f0987ae5bf325d79354d980445482f9d90bc7823455a5209a5065287a943c4a15650bb28213c7d020b8504788776c17b6085b052d878ec154e1f3b05248794c1522095305d68c26c3a9209b119d382bcc3de608b30f59877cc1016174b0b8d831adf19215890f6485484bcb9f9d9d12c82d2414da0b2505b8bbb643d5a09fd0fe282bb5d1d2086b0635ae28415661eb30f398342c17161ef377f47bb662c2694d904c187a0d5ed282d9496c822cc2e36099b0b49858cc3ba61f230ed1bcb65acb21f8f3f3082f14aa5df2d99f40b1fa4607e1ddac96cc59cc15e6090b0ec5bbfa305b315ed05d8876c541d208b30fd9859cc15e6090b0ec5b86643e22f198ca6cc584c3c26b9695c4c82bb4155a9b590ed8821343b1aa0e9634c822cc2d2616ab0af58774c2c061d83047eb5d656b12f1891e5088d3c3ca60ce50f1d87f0c2ba6085b0ad375d661a121ddb05ed8216c14b61e3b0f9d8321cb4620a48cdacc584d3932a6590ee9b35642dfa1d830af5877ac17d608b3055987acd41d20b8b0f7982825ed4208654bf4735662bda95590459879ac1336e310caacc30041a121ded0fd982bcc3b1615eb0504bda85f4320ae1043282e143c827b7d0427859042aaa0935054a856742cc6d6591f4095ac43bb60a49042d82094154e2731438c759663c263e3538818806b4cb30c010ef68584c2d26171b634c822cc3c8215eb0b208760c2aaa16fd049a8f65c152a62b0d12cc584db8b2bc590b928854b78b39c5974b8771663d5afee8ce2cc7a0d98b21f6d7f7473167e8b21ead3f2e7d16618021ded0b099578c17e61ff3055982ecc2ae61f0b0fc58566c1936169311af858cc47b61da30ece8567412aa09350b4a85904104216514ff477e661002161304f28579411ca6d837f7482ab43d5a1f6d454c82ec43b621d8d0fc7a83a411661fb30b3982bcc12161d8b0fd5857ac3e2295992af189404b6ba0bf3744c87dc42d260ab30f4185c943f161dab0b66874843e421d38caccc57b42c260b49059282dc55e322a41634c85a4c2c06a19904c1b8665e3331e09043282f6410ba618af0ccfe86415c1a1998af6ba265fa321d830b7ea1c643a3a0a6904b5875ac3db20ab305d98219418161db36e80892cb8d3308010f8d8226c15661eb3060585acc3d920c510ec062a662c268c195cb4ba2642b120b49059282dc57132af191520a326539331603650c85a4c722e0af2c64cf92641166080b4af4826443d91e4998fd982bcc3b1615eb31aeac26371331f8f3f3082f14b5b9e8998b0987fcd02e20bb30b928864b61330b49059282dc41412f6a104329f985f4320ae13dbea1c645482af19846382b1c3d8e085b0f2d82d6c3bb6173b0a9d8756d52e187198af6a2465fa321d1d04b582acc18161ec904c8a0c643bb60bdb042d8296c154e1da726ae60c6772320d08fe8cc34242bda1edd0ad1858cc3b36179b0f5982ecc175608eb0f05914143d920a3d04c8b7a257233163178c482a449aba0a4910b08569b12330d090ef68584c2d263d970f8d87b7415660c0b0fb587b2413221fd96f44858c47e4a0a910aaa829243c76153b042d8796c2c0e0ac730ce7e86610020c510b1087b243a7220df0b05728662c260c030b0185a4d2b121f1b0ac482acc16e20c2b0ed58586c1412f6a13c5e82e142f464504c60cc584c117a09830f41b1fa41166167305798242c3b16efe905b8823c43ee255e305f987fcc15660bb30ab987c2c3f16159b064d859442d2617252882a7fa63bd21d38f7f4c57b41412f6a1043287e152fd21f11297965fa610021d4104a082f638fd315ed0b09877cc10161e6b0b8d8266d41d2d3910ac4bcf842d261d1d05a482dc42c66085d0f648768c13228de9043282f1512d295e90fc7637a713d295e90fc79f984aa5d95e98684ae7a42c62f18905488ffed5ad1b9e98eed85f6c10b61e5b055387c9d5ad189e98400821ac18d60ab30f5982e2c3de60bd904a082823fdd308010b09a15a413061e8357b48244c3f8ae8e94974822cc3be6082b0ad58286d41d215890500829b4164a0b71637082594571e0b850bd1859548a0992e98af6859cc15e6090b0ec582f2c2d56) (ReplayFast.packedGroup 6 0xc3051e508776c3fb6085b0aad82a9c180e27313dc6be2859892e7490f598573c3ae617f305058272c113609650ee2b51c417ca0ca505d76ef17860a176504f283114f71af8a10f59875cc2fe60a0b04e58226cc95ae749140d8573c12cac6496a3882ebbdb8b1dad2ad86b717d90a0c17040b85add86f1b5c5850f8343591f195c58bb783434a1bea044e2e2c34357cf185c58622b3125738bf81113d276717860a1e310aba82d44e90dc9c58622a2716f71af81113d2be2843d661d730bf98282c1396fec5b256ae7237d8b1e670efbbaee33d8bc30575627bb1618020d090f8cbed1416621f8904248299c3bae0b37043b85e041082ad110471aab153089eac5cf02b47e3558b1ded6182858343c1a090d068682c34176e15b70f5b8765ccbc217b942628581c1a0e0b07042d8556c16b608c705538229c18f627312668990c3098b1ded0f09b0c142a6a344104aa85674118e0cc705638216c14b61e5b0f5d82eec164e1dbb0abd859ec3d4e1e5904ac875644e620b6905098304c3f861e5304998318c3c663be50b8c7ed161a121e136e2285d142d8a09c504f3874dc17ee156f0f7782e2417269e45040fb79143c1a090d068682c3415de08ef0bb78795c2f721eb96182ae515a6f2429b21b0bade4be16fe80dca2f0c1412fa386104638216c10761f7b0f138591499be158d0e91b1085828b152f0f7c827e42cd21670ef22c7ae526f19e458471a8115860a160d0f06824341a1a0b0d0577823bc2ede1e570abe85ee579c243613a3990a6c9d4215af0f5c87b3c2a5eeb790b658272c11661eb30f798ce9c2b62a0e8ee22f0c155a2208e34ddcad113988b15170b878747df809b445ca22b51161a1afa84ca22f0c142f3ecdb9040b82e7c16de0c1f0f5c9837b308bc8457822aa117408a9044e422fea142adea044f822c5f94181e156f60c264117808a1eb942bc681163d72a778e022c2005860acd850b4087f8410220a670bf38745c192e160105808205df70a09b90adc82d9d4d0a0866fdc2f0c15e70a0b6765c2ab445d9829bb8e5c2c2e842fc29d84f9c2c7c64188ae3852ede87a5bc70bc3050471af1e4174223c30f76bb61413d99d85c2028219bdb0b1ead06369c9839b0b08014f4287c641372c8f960c2b86143e620cb1062293bf415e61ef3045987acc2b561e6b0f7585c6c18d60beb13d29d033c30bfd790471bbde3830bc3050ff387cdc196e0b1f5e7c67a17860ae6850bf287f9c3e6e0cb7058f82a7d68f2164ef342c7ae4fc15a6858bf0ab44411c69bb8fd42c2355750b8f055142b4a159e0a164f0fbb85f5c16ce0c4f4b3c74a16125217f70607a11e3450b09b97642824a412ce15d70bfb8303d49c1ec858400857b5860af0850bf287f94102a0c15050a8547417ce1fe70f9b832dc3cde0b1f054f8340411020a1d5b3c7c216100215ed6182af9e42a521d2905948799c2ace09d70eeb877dc101eaf058f87b76e39e0b1f195b8263c162e1e1d1f51826dc170e0a1ee7059b825bc2dde1eb9399961c1610029b05054085a0508f19b05e182baee508f217e50ff387cdc196e0b1f054fad3e3c60b15df3cef68c166f7e9178e182c77b43c261e9d04ce875f416fa177d0fbe8294c2ca617170f8b829dc2cee0a8f04f78227c13be0c3f0b8e83275bc0a160d0f06824341a1a0b0d1bf68337c2abe1f9f066b82ae413722e350bf087d3bbc0b1eb9587c678163ec208e14b02a18142aee169f042fa6ee4119d96058598822dc2d6e9bb90beb61817740a096f687c6e817a40a0b37190987ccc2d6608b30f5987eac2fe63f92e902f88142ddefef8f102f85e4168ab8b10bcfb33e3f80b17b7043b85c7c13be1ddf0f84883043f5608b30f99877ccfaa23a931aa0ae2c4169d84058b09b1fe42a5a1d2d059682a4c2a2e17b70b878747c2bbe1713106087eac10d60c6b0535822cc15661eb30ad987ccc2b561e6b050d87aac3de608f353fc8238d1a61a7f9dda087f7b8ff3bbf90b448225cf885bbf98af68584d8bf21e1d048e8310c2c860c930f3b85fb4183a47d141fc83114fe2183f9eefc858fc2c8a4ef8eefcc238d4bf21fbd067582bac2dd608b30f59856cc3e661df3242a697e6bc6a4240e2fcc20042bdad1f90ac0824a42a521d2905948559c13ae1dd70efbb0ee3a3f3cef90a9b82cdc3cde16ef5f7cbfbe6e3be0c4edf7cd5be43cd69ef9845985b2c188a3bbae77cc200565f20981059885cc42cce15d70e9b822dc3f6e0a7704bb909cc16eecaf9567c85f5b95f3d2a920d062be63d666ad4f97cf33e4159db2f9fb8885f943fce0cb70607855bc163e089f5e7cc2a7d3cf1dcf9c9bc8238d4ef1ecf9bb0fa33e359f30b45667cdd87cc1bd8cf984a782d15d1f1b4f9ca7c830a53cf194f98b0687834121a0d0d05868247c2c3e0c1f7cdc8255bd1f31f9f306f8253b91f317e5045b875bd61f30c29687ce4de411c6ef790f8cb11e381f30b270f938216c3cb61f9b0f1d9032bdef320f75634a11e42ece0ccf0f2787d3c3fae174f513c69de7b6f2693d052761de6d46a27a51f2d88173b6f31f19423cba143d6f3747321b090a6c3d9e15af2b9a854bba6f3170d711464de746f2c7c1040f68de71af2fd78e1bcc7adc143eb178febcd76f4132e1e3f0bbb828fc107e099f6b3c635e78af2c7c10f1f85ddc147e083f04cfad1e38af3c7c104cb615e712f21f19423cbdc4441eec979047199c7b92f3c7c105c7625e611eeac69107b6c5e63f3e0c5f7f3c645e611aa45e2f0bcc333c3e9e1fd70ba7b59e3fcf3179f4f3c6f9e611aa17bd22f1679e6100215ed5a3cb59e4102a0a1516cf6d9e7df721612eb3cf99e52cf308d569e0799e724f209b905328253cbee60acf5e3c82e84928a2e771609892ccea221ff31b298f6db24f3a2790471976f344f3f479563caf1e4d27a094ede3ce04e42b0a9c798ea282515c571ac7985d0ba14558d25b30fa3ce9384159db4798f8c87ae5d0f2c5117c3cb11e6fc168479846a9847bf0f315ed0ff68287451de1e9ef43cc238c168af079046aae743e0f3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3da70f7087e6c18b6165b0ead8216c14b61e5b05ad820ec3d761f7b0ffd8221c3a8e09c7041382c9c2b4e1dbb0abd8261c3f4e153b0b3d87a9c3d8e27311520b3154e1f2ec550ed7ab6e4106a1fd50eacb7954177209cf3f2f874bc8ceac414ef2ac34243bda1e136182aa954139e7e5f0e97af0543bc60c230fe1856743ca60d030b52874cc17ca1d6d37c56a9563bda1e13618282344194a4645045c82f94123217030ace8794c3bfa0c250b69a5853d8ab08f1685c8782398abc3050b72875943a8a09450e97876bc3ab21ea94f908273c124a1f691083af2c42d31a8558400857b5860adf950a94874a413ae1df70b8787a3d7d8a8db974dc87ddbbf2bb7e57bcaac8942fae0c4f05a7a4a53ef2b1ded0f098250c2a861d430f8e82a7413261793066782d142f72157d0bf098a74baf23ca12ed7b03e4d53635bd0ba68776c17b609590f2c87f8c10b60a5b0fb282b94147615bb04bd85bec3d0e17470513830ec137608fb064382d1c184e0c0106848320c2edac3050eac82ff5dd2a16414d4a85f04192216850bba877c43b1217acf74ac30041a120c830bb6b0c1417020b510ad087fa416d2088304fc828342ce21d8905b666a5618021641101a85c642f82443d045c857d412699295e182ac895092a16e50eb287514128a629d0fc7afc9417423da70f708316c3ab20a5b0edd855ed3e427e5f0bc761257860ad22505d0877847b4e1ee10fcd8316c2cb61d5b042d8296c3cb60b5b041d87aec3ef61ffb04438751c138e082705938569c2af609870be387e9c2a76167b0f5387b1c4e622a41387c9096cea22a3152898ab6e468b21f8f042787c8c11e2448b2de768c562bdac305041a87f543ab2b1156a8a8213c13fa16fd386d8747417465bceea8af0c143ab2b1150427823c43c120af30f79822cc3d66171b04e5a84e4e1b61ead38356c4563bda1e136182b98542f1e6d8304688329417ca4645045c824642e06159d0f29877f417860c254b0ac55a42db9e6158ef68784d860a17d93f2f87e3d882abc150ef18308c3f86159d0eb48794c1a061f3d0b529cb643a6608250eb693ac3782b1ded0f09b0c143fc60c630b318794c2b3a0c250efe82f942ba623c52e98710563bda1e136182820c41862a0150ff18318c2cc61e530ace915f43bfa1fad1fb685dd3402b1ded0f098320d860a0c230fe18567417fa1e53068185dd5e6420a0cdbf2c7c651bca16e505dca32e59bca080151f285cc43e6209770b8082c24106ed225313e82bcc11661e6b13d2b0dc347cbb9c57c5087acc13960beb56f2b48941742b6e4d6f2e1714145dcde5daf28584b1bcb161372f2ad7962a5a1d2d0bdbb12c3cbcbb2e5465cbe79412ee89c4fcf2f489417423da74b7282005860aeca50b9887cc42e020b09277e82bcc13e608b30ad9879ac3d1627a50accb0dc42ed208370468832948c89b6e5fc089ee35154996e5c4e2878dc9dfa0af304f9822cc2b661e6b0f4589e943b3215990ad485ba455ddb2e58ea28251519729339683268b9610020a810b408204418220a110b4487a24112e0c97591282d9d52ca8565314ea71e5860ad22505d08f69c3dc21f9b062d8596c3ab6085b052d8796c16b61ddb0ffd8271c3b76157b0f5387b1c4e622a4179c2b35954eca513156dc8239c15ce0bb105e287aa4c939a765841a877b43c26c3050eaca34a43ece08d1287c8fc943d4a5f1d05f29191411721dc50bb4824642e063bc50ace8794c2d521dfd0b6985b739acb27a504c1879ac11660af30ec58782572ca08f105736159617728d290fb36e5971a521dd90fb38771499f1a9658f72878a42c52d2250ef095273a2cbe4650f72827947c6a1e3b0a9d8216c3cb60bbb0b2d82b1decca08976a228205beccb15ed0b09b0c15b8ca0d0d6a2291f443c3a084305218790c3cee08bd2efa8b2fcee52437921c18796414de16af061785da4124a0a0514bc8841bb8cb0b9f042f82dbc141e16b7060f8317d19f2a2250f8cb8193c8cbc0656a2282e7c102e0b6f050785add308a0d0d060f8317d19f21f194832b4197738a599cc832e8895c0cb0ba137faab29380cb15ed0b0985db5860a1e1d04218290c3c8608970f3b8217cb3ea5df5045e82d142f7264d105d08b2fce5421f9b042d8791c2b1a61d8e5d2c2d24164a3f2528fa6ce96141e0d0d5f6264e9618bee8f8f1d2c7a947e49a3a58600877b42fca16150f0a85f9c116e080f04b785c7c2d3e0c290f5cb43e56b8a160d0f06824342a3e1e1f64d2831142c8a1e4f60d28267b934ba1a556888267c174217e10f27b8696177ac724d0d2f7a95834b17e10abe85ee4d5360934ef52c793d738af8a10f599ee34bb724d7922bc875cc141609cb044db2a9415da1ead79f08562412ca0b712226b71c3954b0a6d36f162a962b32d4a50ecc6ca971e4a9f256452b0a94161a8778e152f0c142aae16d70ecbbb1a41742eca5dce2ab297f1421eb30bf9831acf71ad8a4ea52c57b5989215a973a48747412ca083d066c8760bb14b158905b8829b595c2736ce452c7514128adf250aab85b5c3b2e0a57062bafc941742b9c523ce6fc97860abc78ef92c2c3530899f258f6bab444161a0ba168fc63c9611c6ee6105de82e84b6621e0d0586bec838e4b08017c50a8a855342d7210f59824243c1215990ecc8226c19820b215a5087603c64b0c010ef6824a43e5208a904b38759c2bae0bd70bfb8303c191ed925047bbe494177a0a45609287b45de4220f6fc92c2e3d704a5e1cec92c7c65944a08d5409285614168a154505c787bdd0af2b421266fb1083824bfe250bcb604977c4afe258586a15e37c4b0d090bcb8bb6c2f72085905dd87eec10b61e5b0f1d85f6c7c6a85790b0687834121a153105878243c3ea247350524728962c1e0d0d423c7c896a1be0c16d912f0c154d09d225e1828235537728138d112c26e5f84ac5c50bb77f0975b8a160d0f06824341a1a0b0d356e8767c2b3e0c17062f85e7c102e16b7050fab445304ab82593d283115f0219825dde283115e04a0bb942e28573be04b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e136182b7bd416620ab10b5887ac410920b37065b875dc10821eb70adb82edd7dea1f1915d585ee42afa0b457762ba234170a1f85049b858dc92f6a1f50f2c828642b3a08c7066382b1c10b60a5b0f2d87dec3df61ea71398b62344dee1e530ef18bf9bb11b0c250fe1827e3d11bed0d6e86bfc342e36089b064d822cc3d660bb3057985acc3fe624b2ff86f5c34186ec621049b823c5427270db0f5687f1413fa4f8aeb86c77b42c261e136182a64342c6ea1f57e86824dc92f61e59050c85674118e0cc705638216c14b61e5b0fbd87bec3d4ea60cfe86c2494477670daee86c5b2cca2209caf686ed0358c420c377c8685b2c139608b30f59877cc10160c730f79bb033f21bd10d0b1bb4835321b161305e2825942e4a0b250b49942accf65d10d8ef68584c3c26c30550fa925ec3cb20a190ace8231c198e0ac7042d8296c3cb61f7b0f7d87a9da41aa60df506825943c4a17250b4285a4c18c6727cf506c584c3c26c3050ee287f14547e09f8e906c5c6c3e360c9b045982acc17661fb305798302c3fe6ec0de60694be5ed41cc0d8ac4829b4164add00da06c2004126e08f17006bdfd42e361f1b044d8326c11660ab30f5982ecc15e67a8f0fa58792c3fe652cf2ba7780362d9609cb045987acc3be6080b063987bcc674e1589053685495ba01f7f5d09c858dd07eac3050b3cacfd4186e08d10581820643cb2305b0bdd830943f860a5b047d827e367eb16130492825943f8a16930ed19a63b07eb1ded0f09b0c154272163750fa85674118e0cc705638216c14b61e5b0eed82eec3ef61dbb0abd859ec3d4e1e590eac85c64966a08d10bb283394117209f90b818a0fb43eb0c230f3482564597615f8df7af27143faddef5fe7ab1bd52deab6f54d3a82c7c2fbea6f4db7ac5b7c123ea6f4cb7ac2d7c2c3ea6f5d912aebd38deb16ef0677a69d43eddbaf5e17a82e8525ea8af5557ac26dd74ea1db6c57aecbd545ea154ed97aee9d545ea1d4ec97ac7edc2e9ea2f58622bb29385ebbf250fdba73d3f9eb179f0acfa69d43b3d9cf5d912afc95938a174ee67ac24b410ee1f5f4d3a8797ba9eb0c296a22aedd546eab0f50a8b85edc10ee1d1f0eef82e7c4182b2250635a2be4169db0f5c87a85a25808990f58b09abdd5beeac0450fa2823143cde48b8efbac7a7c3fde0b776f226bdd611c6c1756bba87cdc3cde9844ebbaf01142a6e1def05b7ac894189e9ef92c6a6edd6100215ed6182856042a521d2905948799c13ae1dd70efb85c3d5e09a375c6baa10141742ad115aba8238c17ce1f370f378747d30898d758fab8595d8089b575d6888238d82eaf97544ba87d5d988a8404fcbaf0c14192e0867040ba101537721f6105b3625d7a2ea1def4f628595ba2eba1756f92825dd8ce9a1758acba611382eb0b31053382cdc10ee9844ef3ac7834121a0b0d06878783d74ea0b96fb3ac7834121a0b0d0f6f85d7d74ea1ed6e33ac28a5a3f20ba14f626e9d63eea1f0d4d3ac2ad5366a15850b3282e9410cafc750aef8777da88a0b9f0622ac894169dfc75c63a857bc3bded44505b783115644a0c4ec63ac57b5860ab8750a8e82f9c3e6e0c9f054fad3e4188a164edc3afc1d4112e0c976a228205c188ab22505b37c1d7860a807568da87a3d7d8a8db9062287ddb00eb084358dab0c14188a0b850fc28233c14de16af0bdcac894abf222072128967d4c44a0ba1165f85b842bc25ad50fcd8316c2cb6095b042d8296c3cb6155b041d85cec3d760bbb0fbd87fec3c8e1d4705938569c2c7617fb052385f1c3f4e153b0f5385e1c7c6a273174da8288cd5220a9176e27a6d62edac3050f46828b4dabebc14d8dac59142c7dd1b5e18285914188a0b850fc2b5115274a9eb50f1fbcbe33d6b1ded0f09a5ad552ca09430aa18333c2afa201acb5ac57b5860af7956912bb3e417421de11ed387b842fae7e61042787e6c18b6165b0ead944c5508a085b052d8796c16b60c2d051a820d43faa083b0f5d87dec3ff608870ea38271c104e0b270ad3855ec130e17c70fd3854ec2cf61ea70f6389cc43ab2b1150fd5821ac18d608b3055987acc2b561e6b0f398342c1716169b0f79aecd572d209830f41ab5a4cbe61ead0e8e9862c17ba4fcadd9ac5e3cdb06aa54cd9ac30a579aaad1105d0b2b55afaa17e11ed387b843f360c5b0b2d8216c14b61e5b0eed855ec2a76167b1f1aa18d5cc6a16134c9a854b43a5a15170bdb85c3c3a3e15df625882d3b326b0801789abe8d415020897589a7c4d617cef034d89ac2005f46a081106088284416ce856505deaa685ae4215990bb4b0c143ab28d290fb382344a1f2e3a5059c798d63fbe1e9f0f4bbe8d30c6b1df7465c7e8d6100215ed0b09ab0d4123a0c430521879dc2c7e08cf0b7182ef43c361d1b058d822cc2b660bb30f9987a2c2be66ed0d61af50d410021e8105bba8a84c4f9d435ec1a82b3c3eeea2a12d6f892cdf06b16b31d72b3283b06b08010af6b0c15d94a15290e94ba6e3e06b08010af682054142a151d0f9b879bc193e0d01044087a7c2c9e0bbd47eaa2d843be58fd58ac4969d416e27ff4ebeac20042bdac3057182a8f543fca0815060a828542a3a0be70f9b879bc193e0d01044082874183e0d0d5b3c68f562edaf6d50f8c8b2fc2dc2493f0fcd8596ca3be41df59d2a2f05a88a085b0f2d9f77cb5bea2a14740bfa043bb6173b0f23854ec12121e091f1a826c449eafed50f1685624b5aa505b0464b7203fdab0d0905248fc943b5a15890ea4b2e943b8a0964fb6ae9b54112e085f046785ef4b3e9a6d5a8ef9077d674a8bc1756a82b3ca1be094ef56acb55d8e4ab410e56ac210c192e09770f47877bc153e1ddf0f1fb2f042fc2e1a506676f3563bda1e130471b459411aaa2e5646a87b9552ca084304a18550c12ee1e8f0ef782a7c3bbe201b045e855f50ce20ccee46ac57b42c269f550f0e8247410860a430b218224c19261e775912b29a4119d9f558400857b5860aa855040a828542a3a1f370f378747c153e0d010440ad3e42c9ebf25618282e843bc2) (ReplayFast.packedGroup 6 0x1eb9440e856141852b1cd0ba28279c3a6e0bf70ffb855bc3dde0bef720e8293c168a1e45040f856bdea02de44f20eec7342e8a09e70e9b82fdc2ade1eef05f7b0fb43c1a0b0d58f662077639a174504f3874dc17ee156f0f7782fbc185295c5046aaefb4161a84057bf68293c7cb620f6fbf6ec7342e8a09e70e9b82fdc3fee156f0f7782fbdc7d9bbedd8e685d1413ce1d3705fb87fdc2ade1eef05f78795debdadcf8f1f6f791411c6db78e1f6ec7342e8a09e70e9b82fdc2ade1eef05f7883dc177a9844faf6ec7342c1a1e0d048682bbc11ded6ed052783115639a174504f3874dc17ee156f0f7782fbd63dbf8113dc689e95f1421eb30eb985fcc141609cb58e685d1413ce1d3705fb855bc3dde0bef7f6275bb7639a1de70ffb875bc17de17ef0f8c85ee42fc2eec56356822f413061e8358e6b0bb42c8a081f0616820b5ee59c2edd8e6856359d5a081f0416ad5b5639a902d0f67b4db549da1ddb042d87e6c118ed16cd276c34242c261e130bb6b0c15639a0c490ba28279c3bce1d370b9b87fdc3ade1eef05f785fbc17120b9371b68216c177608870ea3b41b4694a1e590bd682fcc3fe616a971d682acc17661da505e287f142b360c9b0a978c26c2d266d290b198768c2b5dd36d8ec589d9d9359e36d86848784c2edab1cd062485e2418a61f9b0f4385d1c118e0a2705b6be9b36adbc30558e685d1413ce1de70e9b85cdc17ee1ff70ab7875bc3dde17ef75bc90d85ba1ae00d0ad7745b7860ab1cd0ba28779c2e6e1ff70eb787bbc17de17ef0bed8e2043cb616a90fdd90de4b2c2152f0ad782f14ca965edb29677e9b618021e130641b0c15639a1de70b9b87fdc3ade0c537e36a70b42c821e5971b0858641105fc6d8684877b43c26176d6182ac73418921de70b9b87fdc3ade17ef05c482e4c192216950f18824d412aa1df50acebee4412d217ad04ac8ef0c168dd06d86848784c2edac30558e6831242e8a09e70ef3874dc2e6e1ff70eb787bbc2fde0b8905c98776c1776160704438751c694a1e590bd685aa5c75a0bc50fe2854bc2b126d2905b8ae0b42b5de3add8e685d1413ce1d3705fb855bc3dde0bd90588878c416a2a5ad050c856bc124a09657006b74334b5bc30558e68779c2e6e1ff70eb785fbce90e583d6ce2726b7639a174504f3874dc17ee156f0f778762c171608b3055987ccc101608730b79bb0344965ceadd8e685d1413ce1d3705fb855bc3dde0bef7c1071ab7860ab1cd0ba282fdc3fee156f0eb787bbc17de17ef78568e18412fa157d04638207c10b61645266f820ec3ef61e2706848784d639a17450b628271413ce1d370b9b82fdc2ade1eef05f785fbc17120b930ac6bd40539021d2360a27c2b7639a174505fb855bc3dde0bef62e68207c185a082d481687b3d72d2f72d7296b25a5d131f72d86848784c2edac30558e6831243bce17370ffb875bc2fde0b8905c982e143f0a15af0a9790d84da520bbb0bdd87eec10b60a5b0f2d87e6c3d0e1747064382d1c2fb617ad4e16832442d2ac5f10f18794b7639a174504f3874dc3dde15890600834243c26c30558e685d142d8a1ec504e28779c2e6e0bf70ffb855bc3ade1eef05f785fbc2f120a6d05b882c9415da5add0f5682f142a5eb82d0ad79b4a4177617bb0fdd8216c14b61e5b0fcd828ec2df61e870ba3823ec2fb69c2d05c0859a43be21ef90ef185a13385b0c010684ac73418921de70b9b87fdc3ade178927f59e8f42c820c7505a8878c3705bb1cd0ba28279c3a6e0bf70f7782fbce1b6e00d6906acfd3205b0c0106848784c2edac30558e6831243d8a15c50ef385cdc3fee1d6f0bf782e24172674731867823443c620c917ee68216c17761d470f2c85eb410321fe90b209d21c18b60935052dbee442af615f5045c7f73618020d090f09ac7343d8a15c50ef385cdc3fee1d6f0fcd825ec2c821fe9253071737639a174504f3874dc17ee156f0f7782fbc2c8a5adf324da1883639bc1cd04478263c3d720c2971927073618020d0962a6829043fc21e110488834442cce15670af387f9c162e0a970b4b87ae5e59a0c67051482c35d59aba85060b7ab3611aa93790471afd35d0a1f2cd8f68b7334174282cd0bf085d9c1852a2f4c166c305c1a1a0c295d4277337819a09974a10bc89411aa164560229337df06a160d626682ef54199c4cd8bb385ee43c621ddb0bed8216c3cb608c70fddb0c158842f501067385b9d9a026edcd066c994d8e49c0cd8471b7d3418529844dfa6c7c65def1df4de182858343c1a090d06868245c2c2e0c170614b6d34548208c7042d8776c2c6209e50f1876d37569a17670622a9533569b1ded618285ee4168a1e310eed82f6c2fb63881042d8296c3cb61e8704638321c3f761e596aa68567412aa1d3d0406755363bda0a950fae875d34a9b89c50bb371537a29a17e7055b8203c12de171f0f8f85a7c3d72c8f90586a8e942aadd14d8af68584d860a9c4d0f0e8247410860c4305218590c11260c93044b879dc2aee0bdf0f5cb693414520b0d420282e855a2208e34f027693615ae0c29492682b7d74ea1d5f0486b8935644a37e6c926c78350499e24d84678311538d208cec126cb41c10beb2257e348233b389b1eb96a7a858343c1a090d068682c35031af04d6c26be135309a1fb764267e136166ec6f50b2b7613799ea1f56cc26ea1341662c84cd426e2135909b0c2950266213755ea1596f826c299c3a2e08670f0ba69d4142da04dc2c6ab4441742eb8d62c6a4e342b0ab78d065b8255c2c3e9a75048f6de37cf1a2bab70d287f5bcf1bdb8d70d2a8a85ab1a1e450aa29fa83b71bb58d70d2b5633d71b0c77058f8235c107eb58d0b22b86942e9d938de2c6b7634196e09570b0f8247c2c8a9b34eec6c5915c34ad58d15d5ad6342daea18d0eab6d6362fc2fcf4eac6c7e5c3a9e154f0feba69d38b1b17777b3a6163611c6be8d04ab85b5c3b2e08d70eabb4635431a1f190622b0a93a31b158505a2aca94d5c1a18de1829d87c3f2d818d8eeb87c3dbce9be8d8600834243bda))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96)) (b12 : f 12 = true) (b13 : f 13 = true) (b14 : f 14 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b76 : f 76 = false) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 27, 28, 45, 65, 85, 87, 88, 97, 106, 113, 128, 152, 172, 193] := by
    by_contra hno
    have : (neg 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 27 ||| 2 ^ 28 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 152 ||| 2 ^ 172 ||| 2 ^ 193).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h28 : (2 ^ 28 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h27, h28, h45, h65, h85, h87, h88, h97, h106, h113, h128, h152, h172, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b12 b13 b14 b22 b32 b42 b43 b44 b48 b53 b56 b64 b76 b86 b96


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x8dc1f5d03ae0daec1ab808ba085d801707e740f3a0b9c039d0ecee0d9c059d04ce00cec3538153a1c9d812702274013a061c1c1d03f6f0df6077686db02db60d6c056d04b6c02d83cda1a6d05360136831b707d60ffe826b41558055a04ad802b034b41ffa07fc1bfd05fef80ff077f41bf80bfb0cfe04fe807f61efc0efd037e86bf02bf405fb873f033f40a5a192c0e2d0616c0f98179a1dcd01660e66813f7823f01534129801fb0426002681e361b8c038d06c68163026343d1b81a306a34151a028c048d0f86c3618161a030d02860fbe83df7e010c0e0d0d060106c3818181a040d8203000343fea0ff407f505fae1df419f50f7a017ac19e811ea00f587dd03dd40eea0b7402750e3af043a003a86ed02ed61db405b504dac1568056a04b5045a03be87cd7039a0d9a82cd406683a6a1935804d078d41c6a06340435041af800d07f541fa80fab0dea05ea80f560dd405d50cea82750075415ab8235003543eaa07541b5505aac06a83aaa0d5502aa0caa8255780550795436f80cab0d2a052a809561c540c55042a801507e541f2b81e500e541b2a0594199504cac03283d2a1a95054a014a87257f064a024a82df0225600941f15078ac0e28362a0b15018a028a86457008a0f0a868502856037c02150e0ac3af8102a001507f203f286f978779037940bc833cb04f200f286b960ae41ce506728139023943ecb81d906d9416ca03641d6506bec1ac80aca196504b200b287997c34c804ca1c640c65801907e941f4b02be03d286e94174832fa097dc02f83cfa01a50352055280a961ca40ca5045287c901c94364bc16483a4a0d240525864902494024b0f120712818943848084a0825c00483f8a0fc503e20de282f1603c40dc502e28671027143d8bf0762036286b102b1603441d4506a2c0a881c8a06450d22052280917062207c281e1437081cfa067d8761036140d0a0a841c850642f02420442802107c1607041b050582c06083a0a1a050502010287017060202028201400083ff20ff986fe02fe407f21df80df90f7cf83be01be415f005f30e7c067c813e608f800f90fbc83de01de436f380de075e41af20578197904bcc02f03cf20e79033c0d3c829e7809e071e418f008f3043c003c87ee60fb80db90cdc826e07ae41d7381ae06ae4157202b81cb9065cc0970117200b90f9c0d9c814e7f824e069f402703c73071c0d1c828e602381c39061c800e06f6417b380f6037640bb033b304ec00ec87b660ed806d90d6c81d606d6416b3c06b01ab209581e5983960196434b3052c012c8716418b014fa027dc08b010b200590fcc0dcc82e6603981d9906cc8166066641333e019806990d4c054cc053001321f1983c6074641a321c7c1e19070ce06181a19050c831f011f4083307f4043e81fa437d017d203e9e007c1fbd05740174c39d009d208e9803a07da41ed20768196900b4e1e680fbd0734869a009a438d303de01d4836a4335013521ea9f86aa02aa4055039530654025487ca607281b290e94834a014a43253804a038a4385018530214041486ef61fc81bc905de82f200f243b93c3390139201c81ec983b200ef43b7b056406de80b243990119200c9c3e901e9207490da401a4835260548094907248192069241493e02481c4906240224c109000921f8981e206e2407121d880d8902c4e198801890f4483a201a2435130544014481224111001121f09e0f08070906840c84c12103c120e0981820682414121c0805bd0cdee0ff007f10df8807c03bc405e307b803b8865c402e03ce20e71fc1378037a1a700271871c031c408e30438003887ec41f6007621db1c0b603d7a19b009b1806c07ac41d630d58075e872c41960096208b1e00b01f310d980598c0d781a620531864c024c402620c3004310418e00301abd055e86f402f443ba306e802e88274403a03da20ed1f03680d6882b400b461cd000d10fa8c1ea00ea21b5105a80ea880af702a80ca88254402a01ca21cbd82940094438a20c50045105c8f01c80ec8836401646199009910f48c1d2019220f1103880d8882c4701880c8882844382008220811800407f840fc21be01ee10770fc1978097a1ce00ce186d802d8406c30cb0045e8718418c008c20861c3f401f4207a10dd005d0876860da001a10f5083a8002f40d43c3940194208a000a187c801c8436430f9e0190834840a4032421e21c3440144202210e10079e8308604200fc103e086f002f040783e1dc00dc102e00ce0c138003821ec181cf06cf4167a02c008c10fa0e0b401d4106a0815002904388302200420801043f001f020781e09801a8105400140c390019020481822000c041a02050019010480e01001e010700818006804140301000e0083004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cb023d8405616820e1d025a816b237cb13990cd244f9615ba0e7b07bd82b2c1f960afb02c387b1235cb0e73024382a1c159609cb05a38271c1c160ef28db2c79940a1a0abb04e5815ec26821e848f32c39cc1bea1a5909c282b2c0af60f7b05a38272c1f9609c702c3876961c1615a58bc283b8a334b0add0739813741cf6057b07bd82b2c13960fcb057d82d1c1f7609c702c3871441dc60f23029184014157a04bd085c810b415da0ef28c12c2aec1396057b0c3445f1615ba04bb055d82b2c13960afb054387b161c7a0523077146b161bc612c582c383f2c1ef618688c62c2a4c1c7910c5820082b74172a0455028644d161ce60ec504e283f92328b04d508a2c3c3417820b2c8b22c100414220b110586471161bf20f048a22c14cc2a21184587bc87012208b0e1d0a8247e1615520a7c8bc2c3c8c1de51b85873082d02270b1fe90f42871442df20f230c6c47a1615ba1df907918148c1cc61905073987d0413f60bcb026383bcc17da13988a82c27b416b91905880282af438d20acb025d827b434d11c0586f481562280b0fc507ec46016152204388802c2b741c7a0443057d82b2c0a0d1df984f682d74093a10f888fcc152c13e51ef9875e810e22df30afb04fd82b2c179604870263853a221f30e1d0a4c47de63e821c51076f46de62f520e3089bcc3b740ae60ed706eb82c9c0b4e0f3705bb839dc0a7a147984f985c84146604728fdcc2a0c16060e3c8ddcc161423720f168edcc2c9c17d21bc08cdcc2a4c1c1511b9859382d5a3d7304a302d2826e235730dcd07d844ae627920e728e5cc7ac4298114b9853783f441bdd10b9856e8130c30b20de28d9cc132424020acb0715838ec0ac20a748f1cc39cc090e1fd9056582fb4168e0ef28c1cc58c41eb91039856185b623fb3048702c382b2c1f960e6b07bd858c409b911d987d987a641dcd16d985418378a35b30be50b188278c20c20e6a8c6cc3d7409ba049d094c45d6615ba0be50b1883b8c13c60b6b079e82f2c13f60e3c8d2cc39ec090e0b5d074683b8a30b304bd07054416615960e7b07ae45e661cf604dc8dccc61440af513998fa082bec274204dc8cccc3d041f52053c8f4cc2c9c08ed1699877783f84139d1299873982fb426911499856e82d740b120e6b02b582dac159609cb05e58141c090e0dbb04fd83b8c3e820f3d07068110c15fa058c8ff4c2b7416060a83071e82bec13f60acb05e5839ec090e04c70a7483c8c26d114e9873983b8c13861fa9077945da61bda0ef28db4c102c1de51369856e839cc15060e3d04fd82f2c098e10688d34c2d741d1a050c8e34c5ca41ce51469827e8392a30d30e1d05ae441a63c620ef28fd4c3c741eb917a98200839ec1ef60acb07e58132c167609bb02d582fd40a620ac105a082c84171a049d0bc845ca61cd60b4702c483bcc093a0bed05ae444a6144a0fd88f14c15440b111629856e839cc13c60de3029183c8c389110298739813741eba0ded09e4c2c740a3a13488ae4c2b2c1f960f7b026e837b420920f5c8964c38741eb91cc9873d83dec15960fcb057d82d1c0b0e198889a4c16241de615498275828ac158d1149856082d023c930e6b0b24c61240b111a4985918128c38930e3d026183bca30930b1d07ae441261ce60e6b05a3863c40b111389820083e8414c20b408cc4c7d042ba1118986f68112c1de51689873987d041bc609e305d9816cc17e6058b077945c2615fa04fd053644c261cf60acb057d871443fe11109873d83dec15960fcb057d82d1c0b0e15d08c04c375416da09f48ff8c2b7416f60f7b05e583f2c1c360587052c839641bc609e306fe82ef41c7914f1824882d0231e30a9d0779443c639621c508fb8c39ec1ef60acb07e582bec168e05870e28857423ce30eed02ae459c61d860e388d38c7a44149205888e38c2b740996042b0565828ac08360bfb072c829640a520f69071e446c608a212b08f58c38241d9209c905c444ac63ba20db88e58c27ec179618b185b58162221631f91024347cc615ba0e7305918128c3a630e3d0779827ec179604c68f18c2fb409b91631826481622346305890918c39ac16d604eb056582f2c1456048704fd82b1c2ba11dd18752816222ba30add07398378c13c60ec306e184b461c7a0e230779453461f8a0a2907f287d4615b609db056582f2c15f60e1b0e2883e6222a30acb04e582c6c1d360f5905ec4714615ba0f030db04614613960aba8828c4e8415f51f91856585e461cd605888dc8c389408911391858e816223b230f9902908396233230af905ac446463a421d808f48c28042a020e088d48c38cc13e51291820082b7415d204e9071e82d0417f60a2b021544c461d4e04f70b90454461dba0ba708f083e9c1d6e053c8d08c100415ba0b410265810ac15960a2b07158106c17f60b61071e814a41cb111e182b98149c154e1ea1059383a9c1c660477027b827cc1f260a728db0c3a0c1c7913618704815cc0b3a0f8905c482bc4083a0465029282c2c1d291461852c86e841f31106185658121a3f4309cd0bd0c3f4417611ba184e082d0227430acb073d47686175205a90cd0c14f41c320f408f50c149c154e0b270753811dc09ee17210239442861e82059105c445c860ae60f4b05a5827ca3a431a01055b45486090e0de28c90c27b409b9112185d383e9c1d6d162185e5814ea34430e3d056582bea384304cb0565838aa30430bd907ec82f0c1d2117c184e9816ca37830f1702ac44f0613960a868ee0c2b74176605b3078983b4c1c7916c1876e82d0c1c86053c8e60c2cd41c7914c187668420231830ec3071e4430613da0e5c8fa0c2b740a060483071e44d061ce60f6d027682d7232830e7307b9813cc0b111641873f838fc0b111241870483ec417620f91076882e223f030bb1077a8159c1d4e09d68ec0c3b740a860a43029e4460614020527054b82e5c1e8204d9028c827441f71108185008382417620fb106e882f442a030b9107c8844061e820b890553868061d4e0de68900c100409960e6b05a082afc0b11) (ReplayFast.packedGroup 6 0xff10512815241fc91e1b820082b741ce615ab05e4810a41e0205810a8583d841de6051d026981624174a0e4b073183c8c08720fd907fa82ad415ca0a6d02d683acc1c920fcd05e6814c40a1a0e9088b5c2a6c1d360acb04e5815ec3c911c6b86e18382a28d7046f09d583f3c09de1daa8bd5c2b2c1cf6102889d5c2b242d311dab85d7856ae15ba0e3d0e64827ec1eba1aab85e582c7431611cab8739870ac3316107d06f18370c1de6051d026983d741cf60acb023d82bec37160baf0ae8470ae08020e4102a0829c40ae21cc9073985d2c1dca0de50e6583bcc1bda0dc3028986b941bc51ccb828e8134c0b660fad0f368111a2e971a93073946d2e15ba0b4707a38131c159609cb05e58121c14f609fb06f18278c1d860e3d0fc5c3bf42f1709fd023646e2e08020add07ca829540b59198b8739837942c620e6b05658121c088e0de302d98370c09a60ef28b85c380c09de0baf0c854742e0b4a0e4a8a85c370c2251190b8a4984e4c38a21f4107d783f3c081e1029083e839ec0af60f7b05658272c1f9604cb058d82cec13760b4705e383a6c138e05ab073c85ecc2ae60e73070e814742a060ef28ab9c5ecc17ea145307ac82b742186157d0bce86de41c7a0a31079e87be22f67105307ae839ec0af60f7b05658272c1f960b1b059d826ec168e0bc7074d8271c0b0e0bf5056e8387c083e0aef02178147c1ede0fef0507811bc139e09ef056285a6415f20dcd0969855f41c7a0f3d075e83b8c22da0aa307ac844a225a70def0a29852e414de1953084083ac43d620ec90773876e43d21195385338159c164e0ea7029383cdc092e11ec8a29c2b7434460e728829c3f3c2f251f938f58842022f271029099e839ea27270e73057d827ec15960bcb073d8131c35270f5d026e814742ed1149387a481324159204e506f282f94081e0fcf0200858c41cd6056b05b583dac09d60acb04e582f2c1f960a2b073d8121c088e0ec7055582e6c1b760a7b04fd83cec158e16890e2882fd425460faf070f8107c15de042f028f83dbc1fde0a0f02378273c1bde09ef056285a6415f214c105338159c164e0ea7029383cdc092e11ed02ac85c8c14dd12a38739838742afa0e5d0bac837b42f091723873485f0c1b7217590771813441b860f21095c86df2344717c307718370c1e7a0ef3071e8169428d117c3856e839cc1cc60f7d0251838f41de604bd06f6828941c1512c386e1842e41dc60f7d071e4430e08020add07398540c367a0e7b02bd83dec159609cb07e58132c1cd60aeb058d811ec168e0e9b02d583bcc0a3a1083073183df40946058b0525838f41eb20ebd021c8124428f91083856e83b8c1e7a0e3d0dbe845f40b111503856e839cc16e60ded026e839ec0af60f7b05658272c1f9604cb073582bac08f60b0704e3816ac0b120b1d08be86df41c7a0f3d085c83b8c16ca0ea3072882d2236fb1709056e44df6098e1d3c8ebec130c3371157d829183cd40b19117d8724815242d3a05308d3ec370c1bc5127d8243857240b0d147d85a0856f40b11107d82438161c15960fcb07bd879223b7b0b1d0bc8456f6080209f105a48128414d916bd856e836f4137a042c8e5ec38f413fa0efd02d6442f6221210288f9ec294c0aa6199c8d9ec4ae41eb9133d858e87e423a7b0e73026e846241eb9113d856e839cc1c7a18dd057d8112c20b1143d86da837443f01103d85618270c25a117dd8a468378a37bb0dd3072544f7617a20bb08eeec15cc16ee0df708fc44776233a04008f6ec40a41cf61cdd098444b763b020ef48e6ec2b2c099613888c6ec2b743a620e728faec2f2c13f5175d85d883bd423221eb08eaec100415ba0487074382b2c17960afb070d838f417920e588c2ec28a41f8a0a048fcec2f540a79179d820082cc40a620a510a784567613961e1c8ccec6db40a79119d823086e123d3b09cb076545a7608020e7b07bd82b2c1f960aeb02d582d241c620e2108a444c7608020a5904e083e62323b05a107a0444763b2204008f0ec3eec1c59161d8fdc82b72343b055505164487615b20f988e0ec278409c20f408c0ec28041bc20ae107a045fb61ce609bb05a383bcc1e460f1d0226447b614020edd07bc82d640ab20fe905f48666231db0a0105f083b841e81176d84f685eb236db057302bb82bdc28f1156d87d383adc3b01116d8936839ca3cdb0acb023d459b61f0a0fc507f2449b61cf60f7b056583f2c168e05870ad245eb62e1a0add08d683f74087a0f4f0d96446b6395a10c5055d8272c0af604dc8e56c623408021b2d0508859142d1a17c48d96c6634345a12c5056e8378c20721799058186882345b0add073983f8c082604f3055783874379917cd829383d02379b040105ae839ec0af60b7b07bd82b2c13960bcb07e58132c1cd60aeb058d826ec08f60e9b055d814ec0b0e0ee3055183d6420ea0b41029a86504209a05490736441360802053507a882e3416920a0d0710829d2331b0555026e86e641e19168d881c82d54150e185107864523636aa0b0c8c46c100415ba150d073945c3608020add0739847d42a1b0bc9021483c7c0b3e0b9f0822839ec0af60f7b05658272c1f960b47074d8161c1dc60f23089483bca23eb1ac50a1a82b741ce613b507ee82f8c1fc6041307a782abc304a04010c34839ec0af60acb04e58132c08f60fbb0c3a8405228eb0a290a02461d6328a0400883ac10041522180507e083c32276b1869056e839cc1cf6057b07bd813ec159609cb07e5828ac168e0abb04e38161c17b610c5077184d1427ca0f23055e814341bea0ef30512842e2286b0401056e839cc15ca1055028082c04090213550baa82b541d0604bd075e86d941b8a186902bd8272c1d3618048baac4f9430d11b558c2882a1a26ab0401056e839cc17c60413026a8387416ba057b04e582aec1f761144882ac2dbc372a1825086246e5615ba0e73098a83a241e9e1645025d82aec1d7617c505658272c1f9604bd05a382a1c1b8e1da4898ac6f9408020add073983f8c08260aaf0c34839ec1596)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6b02b582dac159609cb05e58106c09b60dcb052d83be449812cc1822d83d6c3fdd24c1820082964263a048508ee838843afd2f41856d83b6c13b60acb04e582f2c09960b1b022d83a6c16b60e1b14a0c100414520f99088e8396416820ec105608a00417b209f902b483d62588304cd0f1f4d10617420f11051483f141cb2041b08a88286a5f030f2502b4853424f0313910a8b4ee0667020a7295c0c2734333d3381822986f7a47030bb507c187bbc14be0ac51c00839e44d020ba1090f838ec3e9e053a9340c39cc20520e7b02bd82dec159609cb05e5811ac1fd6059b023d82d1c1f560fbb04e3814ec243e290107798370c144a0ded0705828b41d260b709480c39cc0a3a05ad05d682d4c0b160bd307c583bc439de0fdf0774839241b721e1f04ef4e00615921b389400c28a4080930018792859b240030ecd0bd047ffe27be04008bffc3e4435711bff86f183b0c31fd1dff824382a1c159609cb058d82cec1d360f5905fa8637c2fd918ff86f18278c1b860f2302918637226ff04f90fd0475fe08020b410e1082d8222ff04cb06e5810ac15960bcb05158121c098e0bfb0b1447efe1742192f0a9b46efe1ce6044b02c583eb22b7f0add06f18278c2c52126f0fc583a8a257f14bf0c90472fe1fda09f28a5fc2b741ce60e7b07bd82b2c1f960afb05a38161c1bc6103d04f1478fe203e04cb06e58437c15960bcb073d84df2207f13930e2847f7e3eba1c508befc289438d51bdf872984de227bf0a2102684777e1b860acb0a904677e140205270233864722dbf09f70545827ca25bf17ab05a34737e31be0ef28a6fc134c0b6518df873c8542a21bf0e7302658372c15960bcb073d8121c098e04dd07ae8138c0816180e892fc100415ba0b9507ca811d220bf0f2705538129c1d4e0f97074b86dba2b3f045105d84667e14020eb502b687bdc3f5e19af076b82724164e143d088f83ec22e3f0bc3077146c7e1d6e1a4f07d382e9c2d2d191f8fa0816ca223f05910be64787e1f4a0de90ddc86112243f0401056e82e541f2a0a74880fc477437dd1fef877c812122fdf04f90c5746fbe099a0f830c97477be0ab218cf05ac467be0a4e1c4f055347bbe177e0583029f46bbe2d8211210c76473be08020e2107f8463be15960bcb057d8391c3b811b6f826c83ee226df09e306f182b742d7a1cbc88b7c3dc41e811e6f859382e5c14f11a6f825383c9a24df0add0d24839ca28df0e2307a98392a20df0db5072647ebe14ce0567059383a9c1e6e09d7096e466be381e1b0f077a47abe14021101070446abe1cb20a59079482ca4252118af87e8816c2215f041b070d82b2c17960afb05a3854be1d0e15d08c97c100415ba1ccf05e483f241e3e059f0fe781162305f0415074283c123f9f0e73020d8386c15960bcb05bd83a1c09ba0f5d0b2b8378a359f0ba70ab684a5a399f0bef05b7842f2319f0a010ed083b723e9f0acb05e5839ac16f616488ea7c3c5c092e0b27075383b9c0ace1cb88d27c3cdc156e1c4f859383a9c14ce0de70e5c47e3e1b9a178f850082be41fc216c1079b82adc1d6e0b27075383e9c14ce0de705d387ac41f62124105c883d02361f0e090ec083cdc156e0b2707538299c1bce175d0907c2f4417111c0f880783822281f0b8307cc4603e0a3a0ef28807c3b5c13ae0b27075383b9c0ace0b890f5884f7223ef04a905a047bde139a1a968b7bc28041dba0af90cc881564143204190ccc47dde09f20fb88bbbc118c1c991b77856e83b8c1efa0de28abbc103c22ed1977874583bca22ef1b37073d83dec15960fcb073582bac0876047b057d816ac0b121c510a9b8795c3c520e490237863b4154e1ea1075382d4c09ee17210a228495c0add1b378c9b854dc159a10288a9bc5a6408dd19378e2882bec1df609fb05658272c17960adb07e382dac098e058908ab84e4c159a0b6305ce84b5c148a1d57094b839ba25af0e730aab839cc16ca0a0b07798392c16a61ea10eabc6074139d155787f282e942ed11157858e815723caf0acd02984595e081610488d2bc2ad417591257858e812942b7a0a6d0dbe82ad23f2f161d0bcbc27ec3556151689cbc2afc1cfe1341082885872232f0b6f05f7858c22d2f1c1d050046a5e1d6a0ef4894bc2a9c26220edd029382e9c164e0fa7023b83adc3e7a0a728a8bc2bec13f60acb05e5839ec16d61838890bc58c42a9210168a0bc5c2c1ddd181785d281622202f0add026482b2409ca0ee50b18839ac0ad60b6b07b582b2c13960bcb07e582cac17560a9b025d82eec1cf60507024383b1c14d60a7b07e3827ec093615070c53857442f4e0f9d096184ae22f4f0add0739839741bda0ef30a2983d64254e0e3d07be86f72254f0add079e83af41fb118a7820082b741ce60b9507ca8295409020b8106ee82f74304e0bad072e86e2c1fe2142785e985da2304f0f9d095c8370c1bc610c50748838e43d8e0a290d9c8110a3d8f0b71051645b1e08020add0e5582e0c0906050302c1856ec09920ac9077283794340e05890735815ac16d60acb04e582f2c16560deb054d812ec1d8e0a6b053d827ec2a0e0e3d07ca8295409020b810d8383e7425720dc307058431416261a7a8d83c2eb4371609d307f84541e08020add05e4810a41e0218208d03c10041ce60e4102a0811c414e20e7102b882c041d021cc90fa082bec1df60acb04e582cac1bd60a9b02ad83b1c14760a7b0e3d83eb41cba04d3025983bcc1c0a0dc305f6869ee1d520e91071c471ee1ce60e1d028e83e74156a0ef302368370c09660e0a8addc10041ce610db07208150408e20a710738815c416020e810e6487d041eba04dd096482bec1df6051d05658272c1de60deb054d8156c15b60487051d829ec1e0e0dc3051283fcc156a0ee3023683a8c15660fe5070283ce41d52150a886dc45ac20520401056e839ec0af60b7b07bd813ec159609cb05e583f2c1456046b0735810ec1676047b05e383cac1576052b0723816ac17b61e1b07ca8295417021dbd073986e2c175a0ab302698274c1de6) (ReplayFast.packedGroup 6 0x504929cc3f3c3461393982c18b8e25273139302648103c1f9e0588971ccf76413ca0de5020781004399e0a7102b88122415122bd919ec8278c15ba1393071e83bf47f120acb073d8bcc257b335f119ecc121c5ba205869eecc39cc74e2327105b78c76273b30f2902c98281263b30e791e6c48766205209ed073d815ec159609cb059d82aec1fea050c9e6cc100415ba0e7314a482d4c6ad20f810208828441c220511058883fdc1c1e0a8f02c78153c169e04cf028082a04159e30991354837cc5462044f0d3e82b740ae6048707438161c15960bcb07e58166c13760afb029d83dec1c7a0efd05fe83ff44c620e75075c8293c17420f0f06f68f9241cba04dd05fb828741e920ecd027c83f4c2102048f053383e94164e0b770b90827cc1f461ddc984cc2b7413ba351902618378c150e058704e583f2c138e0f7b17b88c5226a330add073988fa41bc609e306de8162c1de60b4707a382b2c13960e2b071d839ec17360f0707c3811d40aea04330756828d41eba0ea30564813940972056902b048fa615ba0e73024382a1c1d0e058705658272c17960fcb07f58166c168e0fab07dd814ac1c36053b07bd83bcc17161eb907ae82b241eaa047502ba82ab417a6056104f483e641f7a0f2905b8814b26ad3040107398a32408e20a7102b882c041d0205091ae482b2409ca0ee514548baa45f5214bf081c8121c15960b47077982e2c21812fa99af883a1c2c420add054383a1c13960bcb079583a6c1f76052b074883d540a5a09bd17144baa615ba0e731354caaa4455209e29554c2b746ce20e729154c121c15960afb05a3838f41ba60ef29454c39cc16e62b7113e48121c150e0acb04e5812ac1636059b023d82bec1e560e9b07dd884a417da1a1c9094c3a4449e23a289714c2b741c72052918b84e8a615ba0e73071e83bf417fa0ffd073a837b41c5a0bad05f98387414721fff06dc83d624f930add06f18278c09860efd071e8777c15f535c9856e839cc4d920de304f18162c1dfa0dc30761863724d930e7302438161c15960fcb05a383dec09ba0f5d05c585da2519310bd056e839cc099216310d6c82dac09d6058b077e82f2c145610b104fd82b1c38920de294a4ca9244291314986f6875f24293040f1b244f926159223d11de84d926221212310b18840a2549304010739811c414e20571078482c0447e2330905b9837b477113f89856e811ec15f61cc102364ee2615ba0dc30884842bc144a0de3026e8121c150e1ae5056482b2c13960e93058d811ec15f60407079582fac1d360fbb071e828b4343a3b710748828e41c720f59075483da408060fb5052c4cc2615ba0e7311048121c0b0e0acb07e582bec168e0bc707bd838f41de60e23028e83d7409ca0e4a9104c39cc13c620090c6e83bcc1e8e09cb053d8edc240130add07398112c1c460e3d077d8272c14f60fac91f8c3d5449e225f11af8c3b0c1bc525f187398121c150e058705658272c1f96047b05a382f1c1f760f7b0779828b4377e3e710ba5493c61bda0a930261838b41bc613c107dd4bdc61ce60ee505058137276e3178b056e4adc61c76053b056582f2c1d0e047b057d82c1c168e15be98b8c11f40ac205749f38c13941f3a0e4a9b38c162c1dfa18dc9d38c39cc5762327187b6813b415da0e5d073d815ec1ef60acb04e583f2c08f60afb07dd8161c1cf2136e95d8ceac41bca0be51ad882dbc7da135b185b7839cc15f609fb056582f2c090e04470263884c413c53ab185b78100476620a7102b8839e42212285117984e2c60ae60f770b6f4c2c614c60a3705db85dda5e63048704f186d2c3a793b318207839e421793331873983bcc1716044b04f1827940b660447056584122426305b305d98162c6c6305130779498c60a460e3507c64a8c613860bed0bee488c648620b830fbc82d7c2725243197e884e4c53a20e450287828bc21792fd189a082d7c1c8a3f509de8c100414220e11071848f461d5605ab16e8c2b2c1f960b4707bd85d2a53a31f411fa88cb442e953ed19968877041c8e0bcb0a974eb463ffe0a589568c3914281d32d185a38131c15960bcb0223827ec3b8138d1890b8a3463ee210289868c37b441a3181707794fd461cf618ef05bd4dd461c120ab10dc88483a56a30a01070485e3c2d8204ff079b82adc1d6e0b27075383e9c14ce0de705d382ec41f620dd105e88428244a3139102ae4f1460a520ec307cc82b8c16720fd89428c2b2c168e174a9028cde441fc93f91826682b34179d3791873982b6c1db60ddb05658272c1f960afb05a382f1c138e058718c8cfa4443232e9107794fa4667820adc9748c2b740a3a04a3072582b8c1ba618c09148c39cc0b4a0ea509a44d24615ba0e73073582dac09d60acb05e5828ac090e37e104fd82b1c1ed20ef3071e8128c1d860ae29288c39cc1e4a056915e08df84159604cb02cd8116c1eb60b47166083be449820e1b05e58276c1fca0a2502c483bcc1c9204a306dc4df8608360adb024389f041f3133e182c4839cc1be20b1d05428509c0ab939e1885e82d341bdd31e1850083b7417620a6702b382c9c1d4e0517054b82e5c1e6e0fb705bb8275c14ee04d907dc829e43b021721101082c641d420fa30ccf814f416660af5073e83eca4ac30acb05e582a6c15b60f1b02638b9861ce60a2917c0859b41eb20aa50e6f489861e2a0a15026282d14083e0e6f02b782bbc1c3e20a104f78fc8414ce0567059383a9c0a4e0517054b82e5c1e6e09d7162083bbc3aae0edd06e687604217a0b4d06f7813645f020a6f0a5c8808449430a7906da82e8c3f3a0af49050c3d34257d3f2182068b4841dde04cd0df78407c1742117f0a60837ba5a430bb506e6828a45f020a6f1d10837bc169a1bff0fdf8567c3bfd3a2188408d1042fdd3221854b83a5c164e0ea7053382a9c303a10809410c3e8c13e53021857087aba40432fc10fbb4ff0620be2fc1853c82e8c093127c187f2828944b812bc182b48c70267830ded06e182b8c1c160b230c62497060a520dd90f9882b8a6383))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56b05b58b8b409d5292d8739813941dca343508cb4b8b6159609cb05e5828ac090e0fc704fd82b1c43212c2d8500838240ae6399502b78bb3440a20fc50512839bc69220589052482e241f220ab106e883d041e32040907b8816146ea20e330e5f4bb3616ca0ea511488eb3642ea05889566c374422dd32cd827283b9414ba16310735815ac16d60acb04e582f2c1c56041b02ad83f6c177604db06e5827ec355e20f511ba4d536158a0fef10a64e536081e0bef05b78e932429b0b6f05f78287c1cf2040f1d26c13bc175e29849926c69bc1e81224d87f78f1361ce62995147a83db409da0aed05798393c095e059f055f83bfc16120b5f04ff8cd140af20b83072282ed46919398d857d827ec1bf60bfb056582f2c1f960a2b020d82a6c0ab60f1b072d810ac5281348d9bfa8fd443b823a7102ae8111c148e0b4d077282b2c1396046b022d810ec08f60fab05ad83eec4c1a09d307d6816b417e23cd5057482ad24c1b0401056e827e4601a0ed3071e8e3d41e2639d9070082dc41c59300d820083eb40b5a0aa107f84dfd615f60efb05658272c17560fdb05dd839ec088e0a6b051d829ec412a040d0be0810040b660bb3072e82d341da6049307898e3d41c0209d50f634e3d61fe21a56947ac2dbc60ea051e907ac100415ba0e99029082ba416c20e3d07608d4e246eb24c107cc84c741ff20bf9145a83cb252eb04a7059b887e242eb0e6b05b582b2c179609fb024383b1c7d2132759868839ca44eb04f907e88800464420a67026c879ba50eb11f7071e4c1d6143e04ef1ada4fed61ba2106e97dac42043f26049507738379c164e0ea7072b8295c388935b5820082b74696a0bc907e482c7c0af20b8307228ab440836051b056583f2c168e05471d4a4d2d6081e30b4925ac2c8c1ed20eb8945acd5e415b930b582008b0d408e20a7102b8828bc17060e45171a4ccd615ba0e8705e58386c1c8e0e59052c82ecc0b660fbd07fe875725c6b0e730e658cb441de63a9506f68144c2b3a0a46961acfa5456a934358735815ac16d604eb05658272c17960a2b024383b1c1f8e09fb05638c64247ab0e73073d815ec1ef60acb04e583f2c15f60b4705e38271c0b0e210513424eb560a521670956ac15cc1e16050b074a4f3560802044702a382b2c1f9604cb028d8518241ab041b028d82b2c1f960afb05a38fe1256ab31b905a682b3408de057905c1839147aca32451f2a4c5561dda0a1d02ae4f956080232d11d4a8111c0a8e0acb07e58132c09560aeb07f5811ec160e0bc7028d896540a3a04d302c482e941c96146f0ade8128c16822e0504f484c724b2b219507394e6565f02251094cac2a64085e269490cacf8141de53e9586f282f94648a1630934ac39e459293a958739816cc176604d31b184f2563f2e2e38964acf194143e051f05f78103c1f9e3314904ac2bfc1e9a0e5d073d82b2c15f61f411d384cc5616de3615056483b941bca1631073582b2c16560a9b02778541c64893615949281534169a0f4d0566813bc083e0baf180a82e1415de0e1f15824c0567aca324507398a39416e62de505b187d041df609cb07e38d9925bcb14df02238291c159609cb057d82f1c1ff60add02c484124174a146f071e83c4c480a2ff9072583b540ac61f849472c39cc7c0a0ef305a38131c15960bcb0223827ec480a191e91b2c2be458093d65873d82dec1ef60acb05e583f2c15f60b4707238161c7509366582c482e94153a240507254c99608020dc104ea4f196143e39451aa28cd1416de206507cf8dd1240cb0add19528380c3dde058302818120c1d3e057f05bf82cfc454a0e3d057d83bec13f60acb04e582f2c15b60fc705b58131c578932a5939283bba454b0de50b18839ac16d604eb056582f2c145604870223827ec158e27c49392c1334624a2925056483b942c620e6b056582cac153615069492c4b7c2d8d3125820082b741ce62f8505ca83e5409020b81092f8e0041c76053b056582f2c168e0b7b0743813741eba0de302058ccc24f8b0e9f029f8ea12578b278105a683d347f220b63053f811fc15f21b1f0ea7867bc6d8a0b851e624db1623da16f70ef78377c087e300105ef4f3161ce60f4502a282f7c087e3f450779810945af13f45856982a947689374587bf8133454893b45872582a742c81334582cf82afc1cfe2f8504ff4d51608020e4117224e51608020441052083e3c5f0a0ace9722c10040a820f2f17c283aba548b0bbf1bc24c9161cd60b6b027582b2c17960a2b02438111c13f60ac71d424fe160a8e3a8497c2c13347271378587bf89e165b0a33849dc2c8e141dde338582668b8e2470b0eef02668b6162c3a09fb05e582dac5271298585da895e40a9a0b4d07a682b34560926859f4883bca750b0add07398647c3e820bb3104283bcc1ea6058b071e826f415c52085856e839cc1c260bf3071e83bf415c52b059d0285b0435de0ab707538379c6c0a09ce9c82c3f9413b20ab89882c37c40b11210582d28ba427c0b0ded11284b8161be236b89b02c2be43d622b509d02c273c15f20fe104f7837bc580b0a01177c83b72480b0e73026983b4c1de618dd02418cb425ff30401073983acc088e0acb0265839ac15d6047b05a382d040b120ef305d2856f243f30e9d18584fbe61f8609f2977cc6c7c33de1d4f1e7c815641faa0bd50cd04f3e614020edd0d8f867bc3a9e0b591bbc82bd4136a0db50ccc4dde613ae1c0f0753827240ace17fe91bcc6a441f653d79871282e225af32eb907f24d5e608fa09d492bcc82e4537212bf07e78b1e424fa2679073185c7a4cf30add0dbb83b8c2eda113d055e8876258f30add073982dcc17da09c30f1c8137436ee176d073d815ec159609cb059d82bec15760ff5071e82af40a1939b985128c52253730fcf1f5c4c6e674e213930fa04fae6282e10bc975cc12940b1136b9873983a8c1496058b05a4856f415a13cb9876b8375c164e05a705bb839dc2e423b80905cc13244a720fcf02c482dac09d60bcb0515827ec158e1f41080b4d4e60b26) (ReplayFast.packedGroup 6 0xb2702538169c14ce0f9702cb83ac409b224a10f484922e1ce6366d0537813bc09f20fd10d27867bc57022a0b1a798714415f60efb04fd82b2c13960bcb056d83f1c098e0fe507e2828941cde3c5307794a82e1dba05730222829140ade0e6f07d2897cc26fe227505338399c1f460ba305938129c0a7a0b7708c0826dc17aa3ef9173e497ce3d620ec907738279c17ce0b2702538169c14ce0f9702cb83ac409b21e91028c87dda69e70e090739815cc7da60bc507e2828941cde12b91f5983bcc1d163c5305e383f1c159609cb020d839ec1d96056b02ae816241dda0a49181984dfc14ce0e6705b382c9c094e05a707738115c16ee0a17070b8155c13ee0ad705c485c8413e60f910dc883a5414a60a8b07b883e941f860df9053482c127d670a01070481674168e04c7056382b2c17960a2b020d839ec1b9604eb02ae816241dda0a49181984dfc14ce0e6705b382c9c094e05a7027383b9c086e053705bb8285c15ae0b890b9083e4437220e9507b8815941f4a0f41074e828241b6a3fb505dc8677a60670401028a87ac41dce09e705f382c9c094e05a7053383e5c0b2e0eb1026c87a443eee04210734851827da70add073983f9415b60edb04ed8376c5e820acb04e582f2c1f960e6f02658116c1eb60afb05a382f1c138e0e1b02c383be478a60ef306f98370c1bda31490bef82b8c1c7a0a130511837f44982056f07d28d5b43d6222749e29c15cc1d16051d17f181454162a1eb10764827241dce09e705f383f9c164e04a702d383e9c14ce0f6707cb8165c15ee0eb1026c827cc17221e910fbb8294c09e2051917da48a4e1e9204e507728379408ba0fcf05d7810041ce616310735815ac16d60f6b027582b2c13960bcb07e5828ac1656041b054d8156c1f8e0dcb052d8126c158e0f59157183bcc60260a290a3a82f641ec60e9102408a502602709cf06f7827bc5fc70e6f053784dfc09f20fd105338159c16ce322115c082c9c1d4e05a7026c82e5c1f6e0b77053b82b5c2e422ce29571c370c2a160a39071483a4259c70edd02b983a2c13e60a53029283ecc1d2a0b5307d28392c16660a230501811e246c7053905d78c574139e0fcf04f782b74674604c9027283b941bca16310735815ac16d60acb04e582f2c08360a9b024382aac173609fb1e2889e8c09de0e3c93d1c2c8c1ed23ad106dc4ce8e7b4604bf1cf04f68e09de2c2302518158c164639230ee8810041ce63d230f9883bcc0a520b47056582cac08360a9b1b9182b946fc20e59088e82ce434220ac1021c4dc8e08023ad507ec82ce408b20ac107484f48e144a0ded02c488f5422ad3923856e839cc1cd60b6b027582b2c17960a2b0763827ec158e0e3d1cdc83bca58473bbd07a18370c1d8620231e968bb0a40470e7307b283a940b4a0ef30c6e82d1c1e8e0f6905658272c08360aab05cd83e6414b20ed90fff892d25d870add117e8ed0c1c7a18dd057d83bec1bf60bfb05658272c1f960a2b02ad83bac17360fc7072d810ac69393b43873982df41ed23e7d07378bbf415ca044502b781624149223d5058e8900c5086059b05cd83e6c159609cb07e58121c1df60f4705138864250870e7302b9836e41572045105a883b6459060ef307458374c13e60e4b052983f1c3d3a04ad11ea8374c0aba0e4b07768109c1c4e0bcb05158381c13d62bfc9641c10041dba057305a383d1c098e0acb04e582f2c08360fdb05dd839ec170e0eeb05038372c08b20b9305a08c9941d820f2d0776812b448062bfd05298154c13e6053d071982adc3402341c9201c2ddc09ee0af7059383a9c1f4e0417055383f9c3d6230ac95fec5c847bfa11d91a0e4f7f60ae6059d05a9838cc080609f3021a8149452ea38b0977ecdf841596059b055c8e4141db21f50917ec28041dba0a6707338159c164e04a707538149c1e6e0b7704db8275c14ee1721133e82df41ed2053d05ea82bd41b6a0f41173e839bc7cfb0a450a684b9f60aa6046902be499f615ba0573071e863741df60e8b028e8272c13e60fc7072582d4c1f660a530737829141f8a398c9ddec2b741dba0e7305718121c150e0e8702c382b2c13960bcb07e58132c09560e6b05758166c08b60afb020382d1c178e0e9b05ad83fec138e0e1b06ed87744487a0e3d059e814a40b1239b9077984124493a0e4b05338159c16a60b27075383cdc16ee09d7053b814f42e420fb304da8284c15ea0e55053e490f608020e7305be83da41b720ab902288a57415ca04450522815bc1cde38dd10ee83bcc493a04d102508374c080521dd8200837cc1bda0e0b05098d5b43d620ab10788838e41c520b4102108b5b271bb0edd05338159c164e0ea7079b82ddc13ae0a77029e85c8417aa055307d982bd416a6043502014a576243a0fe498aec3d8c16c60f0307418273c1f9e09ef122e858c416d60bcb04fd813bc38a1245d86f782b741ce604ef071e82bec1df609fb06fd82fec159609cb05e583f2c14560a9b02ad82b6c1cf60ec7077582e6c1f8e0b6b02638396c08561dd11f768e2741de6349d82c4892761492391c9c4ec37cc144a0ded070583f941426044505cc816640ade0e3906dc8d5b41e2204510f5882ac2723b0573074582a741c960b531a0e83b9c1fce0b2707d3811dc15ee17211bb6827ca683b04010500838243d621f9305c4838541f220ab102288374423620b490734815a416d20ef102b782d040b0a04c1192683d5a7ddb0e7302b98299c0ace0b27075382ddc14ee172102c482c740aba0ded077983a2c1c9609f305a98ddb617a60fb304fc8284c14a60e6f0522861725adb1a7105584d5b60ae60ee707f382c9c1f4e0477057b85c8446f1366d85b68f2e430113a6d87018290c3b020f37025b82adc1d6e0b27025383a9c1f4e0a67020b82b9c162e0f5706f3813dc174e0baf027782dbc1f9e0def04f78273c349e1eb1070a813e414de04ad14968b0b41eca0ae5052288f541cde30ad1c56ceb347a5a05889856c28041c120a49058e82e240aba0f91077682ac4559a37509e96c39cc1cd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9902228291448f60e1f07e7815bc1cde203b153d83784303a0ae1029383c9c154e0ba70d6782c9c094e0ea707d382db409ea0f7505ba8299c1ece0e57026b82f5c1c6e0db7023b83bdc1f2e0a3706f383a5c09ee0eb7187585c8409b22897029c8ba5c38a20b6302cc82bec1df609fb05658272c17960e7b05cd82dac34e2246708d8816c25d2f0e0902b98107c47aa246718b38294c13e60a651c5683a5414923d78944bc29bc09f221fa904bc39145f0a291a978bcbeec76ce224d05d08f79c176a181d079382a9c094e0ea707cb83a5c16de0bef0207813bc143e0fcf05d7854dc0a3e0b83199a883541cb20a5907348107c09b2052907148bfec25220a6f02b7813e41fa20fa507dc4f79e08020add114d8b39c172a0f95052a828f41d1e052f051f826fc09020b8105ee814fc099a35ea9673ce39c143e2bdb0b4c4e39e143e35451ca282ebc4ece0edf17c28157a4ecf1bef07774ed9e1e66347b05da8103c6ace0e1f153d4d59e143e04ef05d78ca9c52353167876e815cc083e0fb30719814cc13e6053d029283f0c1d2a0a8b09b0860ba48cf0edd02b98107c1e6204b11ad383ecc1c66053304f9814f461620fc3050e879c4151935a7876e815cc14c6041f02a98294c0a7a042304f98168c151a315507264ca9e1ce60573020f82a645e8e0a95078a813e416de0bef07e78387c14de203b05d0860741e620527079382a9c174e0b27025383a9c1f4e0477027b83adc3b022c070e28855dc15f60efb04fd837ec79960b7505658272c17960fcb05b182a6c0ab60adb073d83b1c09b60fc705b583c6c098e0e5b1c1d8df6c1cde056f196383ecc14260a5315e5865dc13e532c78739815cc083e0b530719814cc13e630b106f9828743a160ef297a3cc88417de297b05b78387c083e203b05d08607415c20527079382a9c174e0b27025383a9c1f4e0a67026b811dc162e0f97027b83adc2e421d8112ed88bec083e04d902b98107c1f9e2a07078183a0c38a20b63057d83bec13f60dfb05658272c17960fcb054d8156c15b60ec707e382dac1e3604c7072d8e0ec1cde21fb1e8383a54164a0a6507f2827cc144a0a530c6e84ae41f660b5307254f41e1ce60573020f82f140a4a0fe504f98169464ea0e33077985f7c14260fb29503cb01c14de21fb1d10839ba580f1c7113fd82bec1596041b072c829641c522ffb85b483da4342127fb87398fcec08360a1b070d82b2c13960bcb05a382f1c138e0e8719e5487ee0ae6041f0537852e41f4a0e95053c81494504122fb87e7815bc083e04d91ebd8e65438a20afb077d827ec159609cb05e5839ec09b60b6b02638df6a7af7041f0537852e42fde223b1fe04a5ee098a0b4505b783f3c44c21c5102b78bf2c1cdd2a7b824a827241d92203b06f08c08268f70a1f123dcaf6c1cfe0e3f074f88f6c099a33da97ddc3d2409920bef05b78287c72760f3302078ed6c175e0fcf02778387c099a0589148d83bbc1cd60b6b171d82b2c1796041b06e5827ec7e76203b026282d141cde32cd02b74fcee083e0ba10eab82b8414b20e590293839a478760b270537852e44c75393b85d78103c0a3e0fcf02778fa525c770fcf0277843c24c770a67027c8417c2fde223b873287a4278770401056e82da41ed228749c1dcb98414520fc51ded480ee083e0bb51aa689f2a6fb70f2502b48cf8277b709f914e54af6e099a275a99edc14fc770923db96ed83dbc6bb52ddb87b789d6a6bb70faf12edc103c59b60a9902bc8c86c75b60fcf1ff583ccc44353adb820f82e3c0a5e0b2f075f8b26a59b7041f1bad81654171e052f059783afc1b7e2f6b052f4dd6e1cf2257893adc2ed44ab53b5b85f28103c15de0baf05b782fbc1f5e2b1a92adcce6c44b63a5b1ecd8297c163e0a2f02878117c79293a5b86e48127c153e2784912dc15e408020add15cd82e541f2a0a55051e83a3c0a5e0a3f024082e0417ba35ea95cdc2ebc47d5339b82cf82afc79353d9b85b78100453360441052089e125337041f05d789e140b2a0b8f029782cbc1d7e0dbf073c8d26a45370eff19a24f26e272e2e38964dc36fc7bd5349b9c4d8ac6c7bd5389b82a682d341e9a04cd0566812fc1e7e053f10d58373a56370ac902778d46c1f9e2ccb0b184d46e1ede0fef13c28a46e141e042f070f8107c08de0eef0a9b8e534158a224c990dc165466d5221b885e8e72c4f0a0b0f056f8397c09be0e2f07af8abaa7fd72231076783ffc0b5e0bff06ff83efc4bd523eb87c18b8e27bd72f6b0277897aa6bd73fab0739497ae792a26eb02bc82de40abe31b9076f854dc59d526eb957583ccc44612aeb828f8c3ac59d628d102af4b3ae4f960b85024a81314168a26aa9875c2e8408de39cb0c974bdae15320e7913358f13446d6336b93c2895e246d70401056e82e541f2a0a55024082e041bba0bdd05df851ac635631249335c2b14749a0401056e839cc770a0b9507ca8295409020b8105ee814fc7f5731ab092f838ec0a760acb05e582d1c16f60e8707ae813741bc609e3022586da263570e0311c0486ae1fc21f8f112682b1446c926ab85f7811bc1cde0a1f02b782dbc1f9e04ef0207815e46e563f2b0f6e8273a7e570431081f889826e570b4d05668273c44c20f030741871441ec60afb077d827ec159609cb05e5839ec1d8e0eeb051d829ec16d63c2b18828a0aa7857055d028e86374084a0e9307054a0ae1bda05890c6e82f4c24ad2fcb857d8958413f527cb85f78b72c08dd2bcb86f685f7a679721050779828947d212dcb82bc8287c49962eca9ce5c5e5c38a129cb873983f94140a0e9310684bb2e175e0b6f02778b32c1f9e040f0b188a3427997040f1c684b32e16d61fdf09184932e0a9a0b4d07a682b34081e3a6d05b788d8c45260fcf04e782ebc13de0def076e815cc49160b250537813e41fa237790d278e62c26fe227518f08299c1cce0b6707d182e8c164e04a702d3814f416ee118107eb82b5c17aa172104f982e4415ea0e95156a829340916048c9cc5c3b743d620ec907738279c17ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfef06f78bf5c13dd38379dad8af6c175e0bef05b78976a5faf040d178b82e141bca0f65057282fbc16de04ef02078287c175e2097028f8db5c770a0bb5148d4db5e083e) (ReplayFast.packedGroup 0 0x1ede0faf050782bbc143e0e791c1b81534169a0f4d05668273c085e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96)) (b12 : f 12 = false) (b13 : f 13 = true) (b14 : f 14 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b76 : f 76 = false) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [24, 27, 28, 45, 65, 85, 87, 88, 97, 106, 113, 128, 152, 172, 193] := by
    by_contra hno
    have : (pos 12 ||| neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 76 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 24 : Nat) ||| 2 ^ 27 ||| 2 ^ 28 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 152 ||| 2 ^ 172 ||| 2 ^ 193).testBit k = false
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h28 : (2 ^ 28 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h24, h27, h28, h45, h65, h85, h87, h88, h97, h106, h113, h128, h152, h172, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b12 b13 b14 b22 b32 b42 b43 b44 b48 b53 b56 b64 b76 b86 b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
