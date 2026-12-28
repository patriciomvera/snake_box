import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(22,false,true),(49,true,false),(31,false,true),(61,true,false),(59,true,true),(31,true,true),(55,true,true),(59,false,false),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(22,false,false),(49,true,false),(31,false,true),(61,true,false),(59,true,true),(31,true,true),(55,true,true),(59,false,false),(7,false,true),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 745539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210971) (leaf 4210947)))) (.fork (.fork (leaf 26) (leaf 2)) (.fork (leaf 4506083) (.fork (leaf 4530727) (leaf 4522419))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 131177380490088539141456018)) (.fork (leaf 134705812644067) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 226) (.fork (leaf 11543470124) (leaf 11543207980))) (.fork (leaf 4292891) (.fork (leaf 4301323) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 11274838056)) (.fork (leaf 11274772520) (.fork (leaf 120899075936032527735685256) (leaf 85221748859011)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 154) (leaf 130))) (.fork (leaf 15771992108) (.fork (leaf 129363770408741611182047396) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 250)) (.fork (leaf 128108474212521) (.fork (leaf 128108608643239) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 4473257) (leaf 4407779))) (.fork (leaf 4497955) (.fork (leaf 4432411) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4489627)) (.fork (leaf 4473219) (.fork (leaf 1015176725534081272640691126410) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112709673787525) (leaf 113810124972175))) (.fork (leaf 113809185431687) (.fork (leaf 120900256599719085723451528) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 125907840311429)) (.fork (leaf 4440453) (.fork (leaf 4465183) (leaf 4456857)))) (.fork (.fork (leaf 4424089) (.fork (leaf 123318403422882320981590152) (leaf 129966536164050399005032590))) (.fork (leaf 96216999387271) (.fork (leaf 100617059360903) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4407723)) (.fork (leaf 4407683) (.fork (leaf 4506025) (leaf 4522393)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 87421443301511) (leaf 83022725570691))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 99135754491495030974873608) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 137826103698209809360257160)) (.fork (leaf 125907840344261) (.fork (leaf 114912724066449) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 62128917192781) (leaf 87421577519247))) (.fork (leaf 4473289) (.fork (leaf 137826103698209809360273544) (leaf 109411541508227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 4506057)) (.fork (leaf 4473241) (.fork (leaf 87420906365063) (leaf 108311895646339)))) (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 4227401) (.fork (leaf 4235779) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 548923) (leaf 54430590853123)) (.fork (leaf 54430456635395) (.fork (leaf 98) (leaf 13422362683)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 8255332411) (leaf 8255332443))) (.fork (leaf 122) (.fork (leaf 97926681115943859833552900) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 111225898279995991730552880)) (.fork (leaf 4358499) (.fork (leaf 4227441) (leaf 4227397)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4342019) (leaf 110511187435657))) (.fork (leaf 92919001391241) (.fork (leaf 88255274414894044026257412) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347790445215167578120)) (.fork (leaf 61029808365607) (.fork (leaf 4227369) (leaf 4227365)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 117108525703317) (leaf 106390194929471084095471648))) (.fork (leaf 67626341195803) (.fork (leaf 67626206978075) (leaf 12080078900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 99517413531813)) (.fork (leaf 1351717) (.fork (leaf 95117487743109) (leaf 86321931657349)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4424105) (leaf 12214296630))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 100617059377319) (leaf 1368103))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 66528037642343)) (.fork (leaf 96218610196615) (.fork (leaf 113811198713999) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 66528037642313) (leaf 62129856897103))) (.fork (leaf 13690830907) (.fork (leaf 13825065019) (leaf 62128917192783)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 99135754527527676485877768)) (.fork (leaf 4260169) (.fork (leaf 4268551) (leaf 4243757)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 90671650296583557193433100) (leaf 114912858316945))) (.fork (leaf 112711552868493) (.fork (leaf 100948774286038799349235726) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4211019)) (.fork (leaf 53332690001999) (.fork (leaf 1171471) (leaf 37934023614467)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 37935634227203) (leaf 112434676543674628493180980))) (.fork (leaf 66524816023605) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445145505848))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 4325753)) (.fork (leaf 4292977) (.fork (leaf 4243829) (leaf 4211043)))) (.fork (.fork (leaf 4334095) (leaf 4309321)) (.fork (leaf 4276553) (.fork (leaf 99135754527527676485861384) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4227373)) (.fork (leaf 56630687899719) (.fork (leaf 128108608430249) (leaf 127004935774343)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 137826103662177163849269384) (leaf 113812943986823))) (.fork (leaf 95119098552453) (.fork (leaf 81000833945388945089052676) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 66528440279127)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 65427317907527) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4227425) (leaf 4362543153))) (.fork (leaf 4362477601) (.fork (leaf 62126769446957) (leaf 1777753))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 90719709601923)) (.fork (leaf 4473315) (.fork (leaf 95118293082253) (leaf 127005338443943)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 4555235) (leaf 4563499))) (.fork (leaf 4538755) (.fork (leaf 4424145) (leaf 129968307051481475121987726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 95119232770189)) (.fork (leaf 1695823) (.fork (leaf 1843297) (leaf 1974385)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 11545476112387) (leaf 1957999))) (.fork (leaf 4227381) (.fork (leaf 4456879) (leaf 4440547))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1220629)) (.fork (leaf 4243765) (.fork (leaf 4260209) (leaf 128108474425509)))) (.fork (.fork (leaf 1155085) (.fork (leaf 4210999) (leaf 93696104730989123407855638))) (.fork (leaf 66528440148023) (.fork (leaf 35737953558581) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 100615582834823)) (.fork (leaf 1237015) (.fork (leaf 4440485) (leaf 4456849)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 131407277777123) (leaf 4440475))) (.fork (leaf 9060786307) (.fork (leaf 1105927) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66524816023607)) (.fork (leaf 4260151) (.fork (leaf 4243811) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 7147429601283) (leaf 469803011))) (.fork (leaf 125906229469349) (.fork (leaf 93696104730989123407855654) (leaf 66526963769417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 62129454243913)) (.fork (leaf 1908841) (.fork (leaf 4227337) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 4260217) (.fork (leaf 93091568025198314593337380) (leaf 113643749955257345633878072))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 4227349) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 117877573070759544562450567)) (.fork (leaf 4456839) (.fork (leaf 4424169) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 86321394720901) (leaf 1252872095844639916863203786938))) (.fork (leaf 140200686117039) (.fork (leaf 12953575613) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407803)) (.fork (leaf 4456873) (.fork (leaf 129968307114532419996532878) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 4440493) (leaf 1941613))) (.fork (leaf 121510062301381) (.fork (leaf 131405666967751) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4243725)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 1679437) (leaf 43435608825863)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 4227445) (leaf 117108257235077))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 130307766132963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 4424109)) (.fork (leaf 42336231399437) (.fork (leaf 59928551710789) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 1253401) (leaf 47832447000599))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 40133852209159) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 1810525)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 4227353) (leaf 39034206347267)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 117108525670533) (leaf 130306155323589))) (.fork (leaf 100615985488007) (.fork (leaf 37934560485379) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 4276505)) (.fork (leaf 4292929) (.fork (leaf 4260161) (leaf 4227393)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 35737953558553) (leaf 4325697))) (.fork (leaf 4309361) (.fork (leaf 106115691372719) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 106115691372703)) (.fork (leaf 53332287234073) (.fork (leaf 53330676293657) (leaf 10201030680)))) (.fork (.fork (leaf 4276601) (.fork (leaf 66526963769369) (leaf 91818818592899))) (.fork (leaf 99517145063557) (.fork (leaf 100616656707719) (leaf 127005875314855)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107668971721) (leaf 128104447402149)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 99516071190661) (leaf 29140078370853)))) (.fork (.fork (leaf 100615985504407) (leaf 20341569134595)) (.fork (leaf 4276521) (.fork (leaf 89464347826477860678582308) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 22541666164743)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 119311441666201) (leaf 118209782161559)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 4456871) (leaf 4440451))) (.fork (leaf 125907571875973) (.fork (leaf 39033266823171) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 12644987756547)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 140204578889951) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 131177380490087439629828242) (leaf 119307280507029))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 118208171548823) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 4407799)) (.fork (leaf 4407751) (.fork (leaf 4407735) (leaf 4407731)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4407711) (leaf 66528037642281))) (.fork (leaf 66524816023593) (.fork (leaf 106114751783057) (leaf 149311710749391465442230478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 132386453901671256282251430)) (.fork (leaf 130307497681093) (.fork (leaf 103914386186389) (leaf 4489643)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4456903) (leaf 4456887))) (.fork (leaf 4424137) (.fork (leaf 4505987) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 79791760533807327459983364)) (.fork (leaf 125905692565637) (.fork (leaf 62129454243881) (leaf 66526963769431)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 35737953558569) (leaf 144476007398866557538582734))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 118210990497927) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 137825513366366805143617672)) (.fork (leaf 128107132035271) (.fork (leaf 120900256527653245146988680) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 114908697059469) (leaf 1990715))) (.fork (leaf 942139) (.fork (leaf 1925179) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1335355) (leaf 483363)) (.fork (leaf 1204283) (.fork (leaf 483347) (leaf 1138747)))) (.fork (.fork (leaf 483339) (.fork (leaf 67623924883483) (leaf 67623924949019))) (.fork (leaf 67624193450011) (.fork (leaf 67624059232283) (leaf 89464347826477860678565896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 53332690001951)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 117111478853765)))) (.fork (.fork (leaf 106115557138589) (leaf 90068884532267569981440010)) (.fork (leaf 4210987) (.fork (leaf 35738221977645) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 4358523)) (.fork (leaf 4276579) (.fork (leaf 4342043) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 4292987) (leaf 69826572574767))) (.fork (leaf 62129856897071) (.fork (leaf 47833655336967) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 129363770408739961713229964)) (.fork (leaf 15771959336) (.fork (leaf 139035177055746581992079500) (leaf 4440525)))) (.fork (.fork (leaf 4424141) (.fork (leaf 106113677893777) (leaf 106113677910161))) (.fork (leaf 4456911) (.fork (leaf 4407759) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 47830433718279)) (.fork (leaf 117111747322053) (.fork (leaf 129968307114532419996565646) (leaf 110510650499205)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261177481) (leaf 15944596496389))) (.fork (leaf 15772221512) (.fork (leaf 15772254284) (leaf 15772270670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 106115557138605)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 106114751766673) (leaf 56627600613383)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 4211067) (leaf 1564735))) (.fork (leaf 35738221912093) (.fork (leaf 1302559) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 97316510998665) (leaf 4424101)) (.fork (leaf 35737953443865) (.fork (leaf 15771828248) (leaf 69825498701855)))) (.fork (.fork (leaf 1122313) (.fork (leaf 52228882915351) (leaf 69827243729007))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 22541129293829)) (.fork (leaf 22541129293831) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 69825498701911) (leaf 106113677861009))) (.fork (leaf 106115288719513) (.fork (leaf 106115288604825) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 12953526449)) (.fork (leaf 51129237069845) (.fork (leaf 69826572574799) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260175) (leaf 40133315338247))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 97926681115941660810297348) (leaf 53332555702301))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 106115288719529)) (.fork (leaf 109961363914776) (.fork (leaf 13422977096) (leaf 13423370312)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 111225898279995991998988336)) (.fork (leaf 61029271330891) (.fork (leaf 84628054252200188107210772) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 139639713815581685712470158)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 122606218076311) (leaf 113263120072776)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 80999653353768227677749252) (leaf 4243835))) (.fork (leaf 4260207) (.fork (leaf 110621361574202983892762670) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 112163608428616)) (.fork (leaf 113263388508236) (.fork (leaf 13825957966) (leaf 14698528846)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 91277957943850287122169870) (leaf 69823350956079))) (.fork (leaf 1286173) (.fork (leaf 100949364644900102929465358) (leaf 105181121517887267174711324))))) (.fork (.fork (.fork (leaf 4243805) (leaf 1826911)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 139103053717709) (leaf 12953575585)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 127007083520135) (leaf 112161460944936))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 13423108168) (leaf 154147487882384119948886206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 123318403422878472489566344)) (.fork (leaf 85222285795459) (.fork (leaf 85222151577731) (leaf 40134925950981)))) (.fork (.fork (leaf 4211071) (.fork (leaf 115457138711701987074490430) (leaf 69827109511223))) (.fork (leaf 69823350956087) (.fork (leaf 106114751783081) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 14844279480323)) (.fork (leaf 54430859288579) (.fork (leaf 942099) (leaf 4243789)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4260193) (leaf 103367511432038939215151174))) (.fork (leaf 61028197556295) (.fork (leaf 66527500640313) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627952005219)) (.fork (leaf 4243781) (.fork (leaf 4496334851) (leaf 1275109379)))) (.fork (.fork (leaf 738238467) (.fork (leaf 4555177) (leaf 4538825))) (.fork (leaf 11274616851) (.fork (leaf 110512261243017) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 4440501) (leaf 113643749955258445950812216)) (.fork (leaf 67627817787491) (.fork (leaf 11274616867) (leaf 942115)))) (.fork (.fork (leaf 745507) (.fork (leaf 286739) (leaf 286731))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 25841275035655) (leaf 11275231272)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 29139809902597)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 942147) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 14844413698051) (leaf 2348900355))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 117110136316053) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 47832447049751)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 13422714952) (leaf 942091)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (leaf 30238650343447) (.fork (leaf 35738356211743) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 29139004497941)) (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644179) (leaf 106390194929471084095537232))) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 57730333745221)) (.fork (leaf 65427854876711) (.fork (leaf 65427854876743) (leaf 1646665)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 53332555800609) (leaf 20341837570051))) (.fork (leaf 106115288703129) (.fork (leaf 1794107) (leaf 1531963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107389979) (leaf 1990747)) (.fork (leaf 1990675) (.fork (leaf 1990667) (leaf 1925211)))) (.fork (.fork (leaf 1925139) (.fork (leaf 4243739) (leaf 1794163))) (.fork (leaf 1597555) (.fork (leaf 1532019) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1138803)) (.fork (leaf 67627683438643) (.fork (leaf 1925131) (leaf 4496351235)))) (.fork (.fork (leaf 548883) (.fork (leaf 548875) (leaf 2348851203))) (.fork (leaf 54428711542787) (.fork (leaf 54428308889603) (leaf 4496580611)))))) (.fork (.fork (.fork (.fork (leaf 4496384003) (leaf 4362543137)) (.fork (leaf 4362575905) (.fork (leaf 4362592289) (leaf 53330676293649)))) (.fork (.fork (leaf 1318945) (.fork (leaf 118208171532423) (leaf 21442020302851))) (.fork (leaf 59929625468997) (.fork (leaf 4243821) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 93091568025198314593337364)) (.fork (leaf 140202699514015) (.fork (leaf 25839664226311) (leaf 59929625468941)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 61029271330887) (leaf 98531217785703672605851654))) (.fork (leaf 39035280089091) (.fork (leaf 93696104703966975552176150) (leaf 103367511405016791359471638))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 118207768879239)) (.fork (leaf 61027123585067) (.fork (leaf 51131384569883) (leaf 13422362643)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 14844950634499)) (.fork (leaf 14844816416771) (.fork (leaf 100344827885064449117683724) (leaf 4211007))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 4211055)) (.fork (leaf 52231030431771) (.fork (leaf 21441483431939) (leaf 4210983)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 51129237069837) (leaf 34636696870927))) (.fork (leaf 4260137) (.fork (leaf 61027123585063) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 120900256599719085723467916)) (.fork (leaf 4227421) (.fork (leaf 141453323878914215296663700) (leaf 138005018599635)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 99517413499013) (leaf 69827243728991))) (.fork (leaf 69827243532351) (.fork (leaf 4276549) (leaf 4292973))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 12953559225)) (.fork (leaf 4342113) (.fork (leaf 4358465) (leaf 3959660571)))) (.fork (.fork (leaf 1335363) (.fork (leaf 1204291) (leaf 109963242962996))) (.fork (leaf 4292957) (.fork (leaf 15772475619) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004750229731)) (.fork (leaf 118211393167559) (.fork (leaf 4473321) (leaf 4407807)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 121510330736797) (leaf 140200686117023))) (.fork (leaf 122609439695047) (.fork (leaf 13825761358) (leaf 1548349))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 148707174052606756505026764)) (.fork (leaf 139101174472877) (.fork (leaf 4440557) (leaf 1613893)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 4292939) (leaf 139103053717661))) (.fork (leaf 4522397) (.fork (leaf 106114751783085) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4555259)) (.fork (leaf 2089087) (.fork (leaf 4309323) (leaf 4325755)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 4538831) (leaf 4473287))) (.fork (leaf 4440523) (.fork (leaf 4555183) (leaf 4489647))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 139639713815582235803861134)) (.fork (leaf 4440571) (.fork (leaf 114908697043081) (leaf 15504007331)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 10939850883) (leaf 1925283))) (.fork (leaf 1335387) (.fork (leaf 13691543628) (leaf 1335443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124805778268291)) (.fork (leaf 124805644050563) (.fork (leaf 1384489) (leaf 134705544192165)))) (.fork (.fork (leaf 4440533) (leaf 40133315338245)) (.fork (leaf 13691412556) (.fork (leaf 141452438435198677238186132) (leaf 65427317907479))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 92369177608216)) (.fork (leaf 54431396159491) (.fork (leaf 4260183) (leaf 45631544647683)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 2348965891) (leaf 109962437656616))) (.fork (leaf 47830836387863) (.fork (leaf 13422362659) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 24740957921293)) (.fork (leaf 43432789811215) (.fork (leaf 103367511432038939215052822) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 4276489) (.fork (leaf 2348867587) (leaf 4211015))) (.fork (leaf 4210975) (.fork (leaf 10201096216) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13690830883)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 4362575929) (leaf 62129856946281)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1925155) (leaf 1794083))) (.fork (leaf 1597475) (.fork (leaf 1531939) (leaf 1204259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335331)) (.fork (leaf 4210959) (.fork (leaf 140848787191138354948751506) (leaf 4407763)))) (.fork (.fork (leaf 4456905) (.fork (leaf 13690830915) (leaf 13825065027))) (.fork (leaf 1990723) (.fork (leaf 1794115) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597507)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 103366625961301253300994070) (leaf 4260119)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 13691805772) (leaf 1597587))) (.fork (leaf 1597579) (.fork (leaf 124807926014083) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4358521)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 106390194929471084095537184) (leaf 53332555800657)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 12645390409731) (leaf 139104127590605))) (.fork (leaf 4276531) (.fork (leaf 116008879808643) (leaf 1925267))))) (.fork (.fork (.fork (leaf 1925259) (leaf 15772442787)) (.fork (leaf 15772442819) (.fork (leaf 17114816747) (leaf 4260121)))) (.fork (.fork (leaf 4260105) (.fork (leaf 12080021539) (leaf 106115288703145))) (.fork (leaf 12953559201) (.fork (leaf 138430640403999518663131274) (leaf 4407755))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 106115288719541)) (.fork (leaf 35738356211759) (.fork (leaf 13691150412) (leaf 13825368142)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 59927477723179)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 52228882915343) (leaf 4210991))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 61026049810471)) (.fork (leaf 52232641372183) (.fork (leaf 139639713815582235803828366) (leaf 37933755179011)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 1630279) (leaf 11543666732))) (.fork (leaf 12953460897) (.fork (leaf 22542605918217) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4506089)) (.fork (leaf 2080612379) (.fork (leaf 8523833459) (leaf 7718363235)))) (.fork (.fork (leaf 1925235) (.fork (leaf 1990771) (leaf 7718330403))) (.fork (leaf 7718330435) (.fork (leaf 112711552966797) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 112160387203096)) (.fork (leaf 16846250171) (.fork (leaf 100067638165556) (leaf 117110136348821)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 123317222723171364021371016) (leaf 100617327796375))) (.fork (leaf 2023543) (.fork (leaf 132384387839312852956790934) (leaf 141304224768237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358985951) (leaf 117110136283269)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 134705544077493) (leaf 135805726941411)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4489665) (leaf 4440549))) (.fork (leaf 4309265) (.fork (leaf 35737953542169) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 139104664330421)) (.fork (leaf 105015642841239) (.fork (leaf 140200686117047) (leaf 112710479093893)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 134705007239381) (leaf 103915996995733))) (.fork (leaf 62126769446929) (.fork (leaf 135805324288227) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 4456937)) (.fork (leaf 147498100659037338361987240) (.fork (leaf 15504023779) (leaf 154751987681179281534091488)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 4489729) (leaf 69827243728959))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 121510599237781) (leaf 122713866717087114120544390))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 4407703)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 92487031319405306755432466) (leaf 4325657)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 17044242358287) (leaf 4362592305))) (.fork (leaf 69827109511271) (.fork (leaf 89462576903014139050622984) (leaf 12214255651)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 12080144436)) (.fork (leaf 12214362166) (.fork (leaf 1925187) (leaf 62126769446959)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 11543085091))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 1187857) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 12550832180)) (.fork (leaf 12550766636) (.fork (leaf 138001260109979) (leaf 138001394393243)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16309125196) (leaf 1990803))) (.fork (leaf 16309313731) (.fork (leaf 112162400469046) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 13690830867)) (.fork (leaf 13690830859) (.fork (leaf 11543928876) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 4440565) (leaf 1204315))) (.fork (leaf 1204235) (.fork (leaf 1204243) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 123318403314792081432674440)) (.fork (leaf 2007157) (.fork (leaf 11275493416) (leaf 94569274638376)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 4260111) (leaf 4358513))) (.fork (leaf 4342033) (.fork (leaf 113260972589096) (leaf 113261777895476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261241024556)) (.fork (leaf 98967589650476) (.fork (leaf 11275624488) (leaf 12080930868)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 1990819) (leaf 13826023502))) (.fork (leaf 106114751766697) (.fork (leaf 124808194449539) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 14698217512)) (.fork (leaf 14698250284) (.fork (leaf 12080799796) (leaf 98416693764227)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 11275427880) (leaf 4473269))) (.fork (leaf 4489645) (.fork (leaf 12214951990) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 111610833232003)) (.fork (leaf 94018647187587) (.fork (leaf 119311307415701) (leaf 16309092424)))) (.fork (.fork (leaf 4243741) (.fork (leaf 85837127663781805736230924) (leaf 151729341059218685667492022))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 4522451) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4456959) (leaf 4456951)) (.fork (leaf 4424189) (.fork (leaf 4424149) (leaf 12953575601)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 16308830248) (leaf 16846315707))) (.fork (leaf 16309141582) (.fork (leaf 139035177109791426989342916) (leaf 1597627)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 1761367)) (.fork (leaf 14698332214) (.fork (leaf 148707174052606756505026732) (leaf 138003407855771)))) (.fork (.fork (leaf 138003542139035) (leaf 1990795)) (.fork (leaf 13087367299) (.fork (leaf 139105067245805) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 16308699160)) (.fork (leaf 12550602776) (.fork (leaf 12550643867) (leaf 14698086424)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 11543273516) (leaf 102158438020455122562727954))) (.fork (leaf 4325715) (.fork (leaf 4309347) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 4210995)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 131407143362735) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 11274616843) (leaf 11543085075))) (.fork (leaf 1794067) (.fork (leaf 1597459) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1138707)) (.fork (leaf 13087473688) (.fork (leaf 10939990040) (leaf 10537361547)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 2080595987) (leaf 1275125763))) (.fork (leaf 13825171534) (.fork (leaf 12214558774) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1531995)) (.fork (leaf 1138779) (.fork (leaf 67626072629275) (leaf 1794139)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 138003407790235) (leaf 4243749))) (.fork (leaf 1499191) (.fork (leaf 4424117) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 28039358603267) (leaf 13422362635)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 6107127819) (leaf 1794211))) (.fork (leaf 1335307) (.fork (leaf 109962706092076) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 745483) (leaf 4362575921)) (.fork (leaf 3959644171) (.fork (leaf 131406606491851) (leaf 140203773255855)))) (.fork (.fork (leaf 1990851) (.fork (leaf 1925315) (leaf 1794243))) (.fork (leaf 1335435) (.fork (leaf 31338833158153) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 1946378259)) (.fork (leaf 4362592313) (.fork (leaf 8523833403) (leaf 98966247473176)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 42334217707533) (leaf 79791760605869319544422404))) (.fork (leaf 4325683) (.fork (leaf 29140078338053) (leaf 113259898847256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 112711552835717)) (.fork (leaf 139105067245757) (.fork (leaf 4309257) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 119311441764505) (leaf 122712686017380005652349062))) (.fork (leaf 4424069) (.fork (leaf 132386453874649108426571926) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 119311441748119) (leaf 4456855)) (.fork (leaf 128105521160359) (.fork (leaf 128105521160357) (leaf 1417261)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4522395) (leaf 130303739125925))) (.fork (leaf 17248559295) (.fork (leaf 4522433) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 6913024035)) (.fork (leaf 62129856913489) (.fork (leaf 4260223) (leaf 33537051025429)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 4260167) (leaf 88859811084653856798556166))) (.fork (leaf 4243733) (.fork (leaf 6913024067) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 10200743947)) (.fork (leaf 13825064971) (.fork (leaf 2080595979) (leaf 1597451)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 66528440393833) (leaf 16846315755))) (.fork (leaf 62129722695729) (.fork (leaf 62129856946225) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 119311039013061)) (.fork (leaf 139105067180253) (.fork (leaf 113261912113206) (leaf 16308944950)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 138005018599603) (leaf 138005287166179))) (.fork (leaf 16308863020) (.fork (leaf 93696104730989123407757334) (leaf 62129454063665))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 9866092675)) (.fork (leaf 135801968320663) (.fork (leaf 17248559293) (leaf 94568200896536)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 121506572230805) (leaf 4227357))) (.fork (leaf 16309330147) (.fork (leaf 109412615250051) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4211027)) (.fork (leaf 112713566560397) (.fork (leaf 118211661586583) (leaf 101715094462613)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 139105067180221) (leaf 119309428007061))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 132386453901670706190794902) (leaf 134704738771093))))) (.fork (.fork (.fork (leaf 101717107859607) (leaf 135802102669463)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 122713866717090412722577554) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 4473273) (.fork (leaf 17248559289) (leaf 105014032031895))) (.fork (leaf 88520417992845) (.fork (leaf 125906229502117) (leaf 98967321215016))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 53332689952801)) (.fork (leaf 12080021515) (.fork (leaf 11543085067) (leaf 738254851)))) (.fork (.fork (leaf 23641312026627) (leaf 1433647)) (.fork (leaf 4260159) (.fork (leaf 64324987412517) (leaf 4309291))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 53332690018385)) (.fork (leaf 4260143) (.fork (leaf 4260135) (leaf 3959676955)))) (.fork (.fork (leaf 4292907) (.fork (leaf 6107160603) (leaf 6107144219))) (.fork (leaf 942171) (.fork (leaf 8255135803) (leaf 4489709)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4473301)) (.fork (leaf 134706081079523) (.fork (leaf 16980599003) (leaf 14698143899)))) (.fork (.fork (leaf 1990875) (.fork (leaf 1925339) (leaf 1794195))) (.fork (leaf 1794059) (.fork (leaf 4456863) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1138699) (leaf 1531915)) (.fork (leaf 4424193) (.fork (leaf 4424129) (leaf 17114816699)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 138001260044443) (leaf 138001528610971))) (.fork (leaf 14698373275) (.fork (leaf 12550627475) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 13825564750)) (.fork (leaf 128106595147973) (.fork (leaf 14698111115) (leaf 4325659)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 1532051) (leaf 1532043))) (.fork (leaf 1990843) (.fork (leaf 12550848566) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 39033669476355)) (.fork (leaf 139104127590573) (.fork (leaf 122609573945543) (leaf 56628003266567)))) (.fork (.fork (leaf 4473221) (.fork (leaf 57731273482279) (leaf 61029942616163))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127005875298439) (leaf 4538823)))))) (.fork (.fork (.fork (.fork (leaf 4555175) (leaf 4292911)) (.fork (leaf 4276535) (.fork (leaf 57727112241189) (leaf 56628003282983)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 4456847) (leaf 4407695))) (.fork (leaf 4243715) (.fork (leaf 15772074038) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 15772008494)) (.fork (leaf 35738356146207) (.fork (leaf 97316511015053) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 37850546188) (.fork (leaf 33538124898317) (leaf 41478251061))) (.fork (leaf 4964915) (.fork (leaf 37716295688) (leaf 57727112241161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5145195) (leaf 5227125)) (.fork (leaf 5309055) (.fork (leaf 44297167421) (leaf 5489301)))) (.fork (.fork (leaf 5571231) (.fork (leaf 5653161) (leaf 5735091))) (.fork (leaf 5817021) (.fork (leaf 48458424905) (leaf 5997267))))) (.fork (.fork (.fork (leaf 6079197) (leaf 38387613732)) (.fork (leaf 6161127) (.fork (leaf 126945623549545180858433668) (leaf 6243057)))) (.fork (.fork (leaf 39193231434) (.fork (leaf 6324987) (leaf 6406917))) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 40133034092)))))) (.fork (.fork (.fork (.fork (leaf 40267268206) (leaf 62129722695761)) (.fork (leaf 110514274869385) (.fork (leaf 139035177109791426989342860) (leaf 34637770743847)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 65427989127267) (leaf 109962840309806))) (.fork (leaf 11677884462) (.fork (leaf 11678277678) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 4522421)) (.fork (leaf 4506059) (.fork (leaf 103914386186381) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 112161863598126) (.fork (leaf 11678146606) (leaf 9866109059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 119691183188135269071143044)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 13087719478) (leaf 4440461)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 121509793849485) (leaf 69826975162455))) (.fork (leaf 4505989) (.fork (leaf 11677687854) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 88521357615255)) (.fork (leaf 69826975031351) (.fork (leaf 113261375242286) (leaf 142662397308512430458470552)))) (.fork (.fork (leaf 122609976631447) (.fork (leaf 122610110881943) (leaf 4473299))) (.fork (leaf 4424153) (.fork (leaf 16308879406) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 134702322573477)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 4440469) (leaf 95667712540696)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15369789635) (leaf 124808731320451))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 118209782210711) (leaf 4440509))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 4211047)) (.fork (leaf 56630687883271) (.fork (leaf 91277957880799342247591950) (leaf 12214255627)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 14698266670) (leaf 4227389))) (.fork (leaf 11678081070) (.fork (leaf 124806583574659) (leaf 9329238147)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 34 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 1 (by decide)), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.scIncC 1 1 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.holeEC 0 (by decide)), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 13 3 (by decide)), (sz.holeEC 5 (by decide))⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 19 (by decide)), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19f86708354203271a81069080c040146009f00c98063e0e22039104308710402021fa10260805441f02034105a082544031707e100c54064e060203810ec08360403260dd1067081744031e0e6103608698409a209d100534064e031e0193026881b0203270e610d3082744014e019300cdc2d44032f0e2101484027e35020a810dc08164417220f8103c086e4400820341042081e44013d009b8e308026a03270d2100508094403a21fe080c7c6a04060203410ea0810841f020d4103c08130404c21b8102a087e04388201010f68802ca0317009703288061e1c4201838e088028202a71a81054080c041da206d10025805cc02a60e910d80815840e821d810eb08320407220d910428805ec1f020341036082b0418821ad10420835040f020e5102c887e4402ff0ad10080405ee150202610060805de188202d10da04054e0e82015280b9c6a04150203010020873443f020f8106a081e0404c20cd1021081b04168204d100c882344158209510ec08758434c20c410ea8803443f421f5107a88025c0ea206510da88058e1c420b5080a9c348406021e41064080d4402a605610ec08758408c21d5100b1805be36020ae10e70833841aa208a1002b81d8401421ae10db083d8202c70851043087e8402c6016b86a8833840aa20d2101808028402ae015104a88040416821b8100b3c3e0406810163869080c0411421a5100508054402021e510fc8835041ca1015385008704409420e210150824440ca20ca105508228408021a5100a983d8435c20761002b86c040ac2015f85008760410c21fa100ab8294402b7025100834055e0fc2009680a9c714418a2045102b08760408c20ae10d8081b8410a200510fc883e441f0200c08025c29840096014f87c08098202971a81018083a44360200a300a1871040f221b9105c88044c07021d6101c88051e3b22010080a1c2a040ac207410eb08320402260d910dc0816441f02078101a082104027f06c1009dc2b04188100d3806983482026f0c61052086c040ec20e91002b404ce350200410fc08008c1f020781026086e0408420b81008981b0416821d6104c8806443881012f8041801dc3881012b8f488033c01ce0e91034886a443602012b0fb082f04038200db07b081d843a4200410fc081b8400460f8103c081c4437020b8100618044c3ac1012b869080d843a42012b07108704402160a1101088204401961fe08085c042c1a41012b831082a44052208e10e48832443fc1012782f083d8202470a610ec04047e3c220490808dc3e04370201128065c2244014100ff86b083d8201cf0a0100738024408021c0105508388405421f11048881884194204a1007f8228401c600ca807fc2f04038200db07888748400460461038882b84360100e78d4080c0401ce00410fc083e040f0204c10dc082e040f821c41007f803843ec201c107b08748436220023008982c443ac20311008bc7444020100ff807f8032a0227030102c083444020100ff86908041c01fe08a1020883c04021f06110085c23840a2200a08083c2804382204a1071080a841222062100888328415420e110ee08100417c203e10ef08040e15c21e10807fc03ec01c70d2100718238201f704e105088338404220c110408803ba01cf00db01b08748401ce0e110310813840c220a110710833841e0202110e088304408220811007bc228401df0d2100508004401d71fe107f081f8437c100e785008039c08020be101f0877840ec200eb06f0803bc1ec200f38d70800da01df02e102f0823840c420e2104f0807843dc20ee08075c32043c8206e10d7086c041ec20ae101708738411c20ce102704039e1a421c010550838840542062106508128411c208a10071c7c84014100df86508228201b700e10fb082f041ec2003703b04035e1cc21a608069c228436c200a08067c2d84019703610e904031e0ac21d608061c6a041ac20561064087104017f0041005dc3e04098100b7869082584014100b385408318402820c810057c71840157016106204029e3cc20e6103308698201471a8105408298417020cc107c081e041c0204c1013087e043982004b004fc1b0416821c410e308318401370c410de083202012f04610430801843f410093810081c841f4207a10dd04021e17420c40800bc28040d421aa1000b80e84010e00930200870043e020aa1071083c0405421da106d0832840e0204a100458023c03821ec1045083484014205a104d0806843d420ea08049c28041a4206a10d508005c010e04010e0087c0415420e21078080a8439420621065081c040942008b00e087b04114200570047802843e420f2100274023e040207210d9082c840001008b810080c843a4200008043c28041a4205210490804843c4200030027838840c4100838d408020c168204210e6081e041c021f81041083904144209c08041c6a0404421c21003fc390400de09c0803dc2a041c821e41012083084188100778d40801dc0d8204210e6081e041c021f8104108790400420fc0803bc6a0435821fc10039c79041f82006f8fc0801ae0f0207c08033c6a04008203410f2086b040d8100638260811041f020781002080d041082005f836082d0400b70a8107208790405821bc106204015e178203c10ee04014e1b8205c104e04013e03821ec107604012e35020a8105c0833040f020e010fc0873040d820b410d6082b04190202c106204011e39820e0106604010e350204c104608030438821f4107a081d043681003f85a0800ee060203410ea083e041a821b8102a08040412820140801bc6a0415021e4107208190434820033852080904005f1c410015c31040882002783c08210200470301002087e041f0207810dc082e0407021d8106c0816040201001f81808260403021e81074081a0200371a81054080a0439020c80800bc28040402048104408020400270401000087c04001f0f0103804002e04021b01058080002000f03010e80834040a0209010080878041c0206008001c280404021c010600810041002) (ReplayFast.packedGroup 6 0xc408053c029c16c202570f788082a04af0a01069086c0404ae1d8102308069c07821ef10178873c419e204f10d788388419c20f0101088704413621ce1030881bc401420ae1045087c841e220bd10ef0807c204af0a6107c08230401821f41012b8094c04b6025f8f7880bc204b70d2100c3873c204af1b410fc883bc434a21a61045082bc4041f06f101788084435e101cf86208058402f500a78500879841cc21a61057880bc439e20cf102788388419c20f010e0082d4439c208f103088198401e2040100b8819c43ee2003107b882b841c2200a70d80408de1d221a910d808029c04161e61011b4009e150203010530821c407020fb103d887ec40562010106208009c0b21020b81058073c3b0203910430805dc041e1fa080e7c6a0415021c5106288298417020f8103c08130403620261006087e043d621c4103a0832043c82021703708364400a20c410758824c409a207710d3081d443fc2019b0da84082e15021c51062881c4418c21d810530812c417020f8106a081e0404c20541055887e043d620c8107208358402c20051062080ac439621b7105b88050202ef03010080808bc02ed022387c080102041f0a0106908054401421c1102508388405420d710328818841542015701b8810041ce208e10eb8879c202ef0a8101808040403fe1e5102c881d041a82078106408394410820d910428805da014f0a010d408348438a20c510218820c401421c1106e8812841c420ce10150835c4152205d10550815c412e200a70eb08298409620b8107c0835040f0204c100d880984018200b10fc087ac4041e1c41076881d0408020c810f208085c02e206e10f388014409a202228107c28041502009106308100419020e7100b0819c41882095101074029e014e0e610d388698202a70a7100a987a4404161e6105b08073a04a70de106b083d8436c202710450832841aa204110710833841e0209e100f0873840c2205b10e3887b8418e2047101d8403fe06a20a41007f804da049f0ca10ee04068e034603b080e7c398434c209d100e7808ca04971fb100804091e350203010e28815843b221c41026083e0400820a610438834c4190203810f18801c43f620fb0811bc3984046e1a608121c2a0400821cd107c08350404c20ab1011fc3104056207b0811dc6ec402810237811983884052201ca8119c348416a21c1107e88081e03a200a080f1c1944176202910030808ae37c21a3080ffc6a040602071101c88025e3882018b8080804ae0f221b9105c84082e14021a81069080c0416c2020b074886a4436020227038880e4410c21fa100fb804ac03b60a5100c58025c3882065103a0807fc1c4201ea8105c082c1c421c0104f0807843822022b0d808078c3b020a6105c083e040f0204c101308230401821f810f5887d04040e0c810fc8805ec06a21a5101208228401ff076106a880f0419c21ce101d84081e14021a8105408714418a20de103a08358402c21c4107b08310401220b310200839043b62005106d88081c3dc21a5102d84078e1a42046100d380f040142076100a88078c19c20d51045086d8401fe023280f1c280413621ce100f1408ce06021a510db08081c1ec21d610d70875443c8201010117c01041f021b808115c280435020301011381c44072208610fd0807dc0256040105288062c3882074100ff8040402a202028113c6a0415021c5106288760414c204b105c083e041a8207810260806c404c200c102a0802c43f021eb1010f871040e820c810f208085c1b2206e1062080144158202238758824c2043f1a8105408714418a20c610059832041c821c2106b08058400a20c4103588083e05621d308105c6a0415021f11048881944194208a10ee0869443562020b01078760414c204b105c083e041a82078102608098401820ab10fc08085c0e8201610e2083104026e021b8158872c2042f0a810640832c41b220213816883102041f0a01038880e4410c21fa100fb804ac03b60a5100ab4082e14021b01002b81d84040e1d8102308078e15c201e30de883c42040f1a8105408260414c204b107c08350409820261046080304116200b10fa087cc43f2202d1079881cc40e820c410d988710416621c610198874c2040701830690407fe15021c51062886e043ca2059107c0835040f020041053083e441a6205310420832043c821d6106c881b84188200510560824c402621e3080c5c3484060207910dc882e440202015100c5407ee1c421c1080fbc280435020d21018083b4437a21c4103c886e441722010100a881f8401421c110710838c40ca20631004b407ce34620a3100f7c08c419c2055080f5c7044020201e780a88028203c70a0100958077e17a201db850081004386201d78e0083884186101d385708774407820f1080a9c348402a6043104188028438220e210f88824440ca2019380c98071e3ac201bb80258070a03270561050080c040386009b01c0811843b220e61008086984072207d10d8087e841d220ae10ee883d4407820061001883c4202a7015300c986c041d2201bb00e1876043cc21fd100e387044039f0e2101488398434c209d100e5c1d443fc101c786908071c01420b5107108328405220e61045086984002209d10ff04026e35020a810dc08164417220f8103c086e4400820341042081e44013501c78690802841cc21a6100e8827441fa101c38d4082a0414c20b81066083e040f020e010260809843f021cc1004dc71040d820b4101108026a03771a81069080c0408c201a701e081d840356015b0f3087644020203d103e8871043f4204c1003183e0435c2034107b081b04168204d104a8806ec01421b610450832841cc20e210d3082d44037f0f510330406ee38220e210328801841ea200d680adc28041a42030100d98040402a200a10e08838843e220911057083c4437a20bd100ad406de14c21d6080d9c6a04060203d10ea8871043ac204c100d7c3e0414c101ab8d4086e0417220f810dc880d040f220b4104c887102034f1dd10ee08068e39c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b91072882104172201010fd88754405661a6107c48018c1b821e0903b083d8405ee066101818052437820ac901738310436020c490e5840e0e38020aa1071080a84194204a1006940dfe3502030101b7c0d043a820f8106a081304370205410e208040404de1d510f6880dcc0281037b8d4082a04060200e105e081d8406f603410ea080dbc1f020d410de08130404c21b8102a0800cc38820c41008080b2438c21d5100a040dee1682037307c0801041f1200da81bbc7ec43da21cc88019c6a0400660a8081b9c6a040982032281b7c6a040682042107c081e0409821f810e20809bc1991036b83c480dac01c21f6107b0819041f12035e81b5c1d041f12033681b3c70040801033781af8782409920f61017b80cdc06c706c1049880d041f0201b0819bc134411a203370d3040d7e350203010033879041f021f810dc081e040202042103e087b440d821fc104644052e35020a810064804cc02261b8102c88026c1f020781036880d0400ce084100a581b041b820741019dc2b040ec20c8101758310206670333019d80d6e090200c900e340cee1502030101d080cec34c208d1036080d0408421cc107c081e041c0201b1013082e241b121f490dc087e0410420101002981d8437120741049886c441e920357062080bac1f120c808175c0d441b2202ea81abc260418a209f10e4481d2419121b48819dc2d2406a606c1026886e241f12007700708782406760f6081a9c0c0406821cc107c0838043702082100808014c0ec20bc10dc480d2406a50303869080524014202e707c48704436020e21010b8328434a208a081a9c348413821e0907b080d4c0ea21d4907e887f8402920187014840cce3502030107c4806ec01361d6100808120407420789019987104012200830384803841b821e0903b080c0c1ec1035386908174405ee0ce106a483744014103038dc480bdc06961a6101a7810840f021f810181803fe360203c100d38118401fd030382a480c0a069f031b017d8098435a20f8106a0819241492068900c440d2e140203470330808cc1c420c3106d0806841112094881a3c28041a4201490f2480cba068702a1055040cce09821b0902208392400c60f8106a081e041c0200e10f0480d0410e20649072886924149202490420871243c020f61036082d0409a20333019fc69843712033b817b80cde0ea21b508199c2a04060209810e2880bec04120689062080624058200d1062480c4408920a890e5887d041de21f310424801243f11032f820080cae154202a1025080282064f014f062040c7e3cc2031e8191c6ec43881031f87c480aac090203a103c486e240585031b854081b04168202090e3083102015f0341036040b0e05961df101618010439a21f8107c0835040f0204c1013082e2407121d8906c48162413120541021081f0435020301018b83604055e1d510f68802bc061706c1015980644061100af8d4082a043d220d09015d869841e821c41013783bc4028200af018540c5e06c203138d4082a04060206c105a080644388200830e10871843c120189062087a24061f0e89034440c2e150209810d448302438c20a89062080a2439120c89024440afe034202bf070440aee0ea202f387e88066c3fc102e786908015c030e0ca08161c036c058602e700d08382408c202f30149828043c120f61015d8222405ee066100448698205ff0e21065040bde16a205d107108338419420dd1006940bce140203010179837043c12076107b080aec3e120f09017b86c0406c2009b008086a0405fe1c41038480c0c060f1bb105a040c0e06821d4107c08350404c20541005940bfe09821b09022083e041a82078101a082c241082030901b080aca05f71d09068481b0205ef0d21002b832841c4201e10e088028436c205e1028440bce15021e410720809cc06a2044103c08210402c20c4101208364405df07610175c068c360102e78690836840c1202e3871083c0438220411045080b5c014102df86e080b6e0dc20e40816bc6d841ec202d38f0480b3e1ac21e408165c28041be202f10e78813c41c420f010e0081824034202c7848480424080102c38d4083b4437e21e410f0483d84056f02bb0704836840c120e21078087044082200d2815dc2804057600d30e08812841c4202a106d082a84056d02bf85048100205770a010650810441c420f010e0081824056f0401050480682034703c100d18015a05670a81036082d0404120086807fc03fc38121fa1060482d0402821d4106a081502055f03010e2880404081200278dc083e041a6102ab8d4080c04014e023f040483604022600230dc082e4401b60f810dc881e4401ae02ab074886c040ac21c4106308320402c20071001340aae04e6000902b080a3e04d6009b0ef84035e35221ef104e8809cc3be21a61000483fc40135023f811f8035c0fc21fa1014780a9e070202370f78877c2051f0461015183e04008200db014740a8e060204c10dc080a8c02021ff104e88698205471a8101e881f4438821fa107f883d4434c1029f871082a4205370e210108870440de200d2806bc09dc08c200d70ef880a0c01b61d9102b080a5e03fe1b0100d380f040ec20dc10149c09cc06c200628147c0c0410c207d10d808069c078207610ec880a2e1b8201010095809ca050f1b9103c840a0e06c20132813fc1f440fe2027b808087444388100d786f880bc439e20e2101198035a04ef002301c08036c046e026b0ef8409ce35021e41072086fc43882026f8630803fc3601026b8690837c417e202f10e78813c435e20e21078080844382203f103788099e01421fe1000882282047f1a81054083a44360205610ec8807fc004603810530812c41f020d4102608098415621c4106308320402c20071011f4029e1cc21a6104e8802dc1ba20ce102e881d441fa1025b8eb08096c014d02638e2082cc41881025b86f88097c39e20253871087044016d00a78ef8808de06c201ba80a9c7484038201530ef8837c40be2023700534082e1ce2017102004095e13e2) (ReplayFast.packedGroup 6 0x1d1902edc101c05bd05d786e08390209c70201027181c820ba70899004c87c640b9f0407007940fae35020261042083e040f020a61022080faa0b8f05710e4882ba40b8d05cb8194874a41be200030710830c40c421c3100f84171e096e032902594170e0e4205430650416fe07a61c9082ddc3c643c52071902dbc3384363105b385e882c620b5f03190030416ae194206f107108084418020c2901e9815c2030f018705484169e3fd2044682d1c35843a31058f834880f4c0b1e08a082cfc72440ae2059b8574812da0b2f0d19028c824620b2700e105e0804643c8206e10f0c8101a047f0e2106b84029e0402072107e486f24179200a7011f4163e05fe0c0082c5c0a7c3921054782a3872440ae21ce9025b4161e1b220c4082c1c38640ce208890200415fe350200410fc083e040f0204c105c080faa035f030100ff80404070201af0dc0415ee15220ca10dd081864143105778390815ce0a360a1882b7c21443681056b81c0875843b2201fe82b3c3fa40431056385d4870620abf00b705f887044053e057081f5c0fac3881055b8e2080f440201055785d4830620aa7040706404153e175206a1020c4152e1dd20819000c4151e0e420a9102a1c388408c504b7810081c843fd204b6829dc00040a760700829fc3fa40fd1044383d4837040885053b8780814a4016d05378710813ea0a6705e10dd0414be37d204008295c338417d1052781f4877a20a470721028fc22840a370de90f144145e040205710283c17a40ce104fb83908118e14d21e288221c110c08c604fb04f4807a43dd2050706b4837c40a26003301ff805843c8105138d4081b440a2604c78f488102c098e1fa88289c0904097e04ef0d408008409d602230f204143e035204c28283c6a041dd206e902d480d84091e0f8101c4803040a0e050b83688142c097e08c88285c6a040042024102754141e06121f308247c71440c920d3102474140e079e03d2827dc133c09f60d68827fc0f4c180207010694838841e0202a10650814a41252046e827dc0d8435020a810d748290404820f89027bc018c3882006707c0809841882007b056087e040d8207810210413ce0b5209c08277c16a41191013f8d4082a040c92082107c083804098202610e60804fc388104eb8d4082a0418a204c1013082e243e921c41062087f041e921b110da48722209cf1c010f8082a841c420f01015083284165204a101e54138e10520ae9025b4137e13820b4104108136e1c021cc08267c37c4099e04da8265c111c392104db826d8122e0dc20680826dc136c091604cb02544122e1a42072102b4810fc1c420da10e78832843f9201a10ee0822840b4202e9005080bc40a520f6902454136e099603f6826bc192409a700bb0e204133e099604a90163870043e020aa1071083c0405420ca1059481284086d04cb80648102c3f520bf10263c11cc098705e10e48412fe3502064903e083e040f0204c1013087e0400f61c40825dc73a419d204b78000878a41a5202a1049440b1e058e0a008259c20a439210447810081c8418020a69022380002095f0a010274823a4080104ab809d87102094f02a90251c053c080d049f854080d8411920497024dc03a43ed20c40824bc6a040d820b410fe080c8a09270f6901784123e081209c08245c3c0416521e288243c1da43c51046382318104a09070d410ea0411fe3fc2047b8db4878a208ef0ab106a0812c208a70a91071087044075e04528239c2a4418520e2101088704414d206f10237c02dc0795046b85c08758207e7007701f94119e15220c2907108084438220a69037880f2a08c702a90e5483e041a8202610e688101c1f120e40822fc03441681045b8f3882da4392104578d4080e043ac207f107f8871020887036902214114e1a420429061483c040422044f830481bc4089701a1045081684014104478eb4878a208871a81010086a84175203a90ed4835a409521c4106f8815a409821b0907c08350412d20871015483944086606810209805a43cd2003307348110c075e1c110294838841e021cf10380800040cd202f10d34836a20887043f07108368403421e610fc8410fe14020d210e008704414d203cb020883c040c121fc900d0809a40802043b8e3480282086f03af01e5410ce0dc20c6907d8811a410d20068820bc03843ec20bc100e087ea41f5207a9020b83e240815042f800086ea40ce1016780b382d02085705a905884109e388206410211c6c443d51041f8d94878a20837036103604105e35020ba901d4876a438821b0906a082c241ca20f8906b087e441b520ef101844104e0b520ca88207c26a403521e708203c101c1501040b85408100c0c821b110f5483aa40d520f8106a08010435a200370203c6aa415520c408201c6a04150203ff001b86aa41552003306208098410820f8103c080aa408820ca901648710207ff1a810020873441f020d410260872a4388203fb816482904195103f78dc4812a207e71a8100318020c388103ef8454802a41f6103eb838880e0207cf1f2907948238207c70d21039081ca4365203df805080f6e3c52052901ebc3c04165103d3810080ca43a52000081e7c30040e020d29071083c0405420ca10294824a407970d21039082284078f00a10094878a2077f0e290e0480efc05e103c38e9883102077f1cf10278838841e021c11030480ebc1c1103bb81cf81042076f01fb0e7840ece1c420ce103148738414520ae081d7c34841a9200a081d5c0a7c3821029b854880a6c185103a78114874c2074704290ff080e7e1e0203f081cdc70a402810397837880e4e04220c2881c7c0fc407170f01021440e1e105200008181c382400521fc881b9c03240701033384e083e040c91031f810081c841f9207c90de482f2407921dc906e481724139201c9009087b241d9206c90d6480c7c0666043100a5812040742036b03c480dee3502030101bd80dbe06de06c081bdc6a0415020301026880dec06fe0b4101b983e04008208710dd8871043612044103c8835040f02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0101b486a843a421fd10470838443b62019381f0810020acf043102b3802dc38220e210f88824440ca20f8905b086e243a4204810d5080d8403250567877486e240901057387c081bfa0d471d49035141c6e13720fe88351c1b4c0402072107d081e840d461ab88369c1b4c0e36057781008000418020d29071080a841942092902bb41c6e14021cd9038d806e40ae600b70ee0819dc19420de90710809640d4f1eb9052c41c6e0e360b61005b870440d4e06a3071086ae439420ca1050c818640acd06338319834820e37029b038d41c7e1d7206b90e2041c6e0bc21ab88367c08040d9e071b038f82ae40572072a83a1c0e2c11e1073f8e5c819c20e770cb9025c871020e6f1a71070c41cce117200608397c6a043b5203a90e2041c7e0e3e0121040081caa0e3f071f01ec81a8c0125071f838f86f641392072e8391c2bc40e45071f810081c840e560fc903e480f243de202f1038f86bc41c4202110e0881bc4016e1dc08397c1abc0d05072b83578143a0e4f072100f0829a43c520de9067483a620e470a0101008348401721f3904e480f6400020f39039c819820e3f1cf1054881a4c01260682838dc34840e4205d9046c86c8416421d3906ac81bba0e2f1ba9020041c4e35020301072c80e043ac21d9102b08156a0e1f0a91036d814e20e170261062041c1e1e7207390da841c0e1a820e010d24878040df506ff8ec4836240df70a890424419fe35021b39059c871020ddf020105f887bc413b2029101f8838841e020c010214872440ae206f78e7487fa4000106cf8100834840e42069f07d087fa40dd605d9046c80ce40de606cf037b41bce1dd206f28369c15cc0da506f7869081c840dd605d9046c803643a720d59069c80d840dee06ef0fec81b9c152204290614838841e020211060087d6407e206f100478770439d204310ea4814e413b204d1049c81f8402721e39032b838e40cfd06f7876c81bce3fb206ef8dc481e243b8203bb031c41bae0dd606af037341b4e140202010d1c828e402b200b703694126e09360a8082b9c1c8438220529071083c0419420b2902b941bae13920121035181b9e0bc21d490e4841b4e0da61dc0828dc08e4387106af835781c820d9f0a01069081b3c124205590090830e40e4205e1026182a441c4201e105348146c087106cf869081c840d9e08d9006c81b8e0bc2025101708130c36b206df854881b6e1c421f58836bc09a4107200388359c3d441c5202f08367c1c840d9e1bd905ec827240d6506d38650819dc1c420de90674807841d3106cf83518130e04a204c281cbc31041a821ad0834fc1a7c3fa20b6102b880e5c3b8106cb8d748054a0d8f0391008041b0e0d421fd8835fc79241fb207d8835dc0a6c0d05056b80dd8031e018e056a834fc1c840d3e1bd905ec8272407b21dd90359c1a0c0d5f06af054841aae1dd21b8906ec41a7e0d3e06ab0359415ee1dd205338dc4822020d670d21039081acc0bb208d902994194e381206528299c14cc08520f0101f88752413b106b38359804841002069701ac875641c420ce105ac8045c374104838241807620d0f07810fc041a3e3db20ed9036c41ade35b21b91056c41aae140206ab016c8736419b206b3069081c8411b200d90d9082c841eb2057102d582a4416b20a190710833843eb21d59035b81a3a0d570d21039081aac19c204d90eac81a1c0d2e06b3046c8036436420b2106ac83fa40432057b071087d641eb205ab050c81ade0c3207590dac41ace0a6606a3869082a4418520e210108870440de206a28357c388418520a69010881bc40ae506ab85ac814ca0d4f0d2101ac875641c420ce10e08835440d4700a10db0828620d3f1dc103788084418520532834dc3564011d06978500834840a420559010c41a4e0402072107e481f2405e1068f8500808643bc21e588345c22c43661068785008080412b201590f2c41a0e3a92063e833fc011c10b10657872c8195a0cf7009b00894147e0e420c0106948388405420ca104948147a0cef07210335878a401a602ff0534419ce1bd20ce9032c8696411420a590650819be1c4202588335c1c8438220529071083c0419420b29028f4199e14021fc90704800a40cc71c5902004197e17420b40832dc6a0415020c59022c8216400b106578730875820ca70e290ee84193e03521c908325c7e643661046b85d483e620c1f1f81030781e043b22046a8323c101c1b220c8082b7c6a0415020d9106208098435a2084107c0835040f020a610728811043882056102b781e620c871b890dcc418fe39220ce902a3418ee0afe02de831bc6a040602005304e083f04020202c905cc8710208ef039901c880e0408ee0e8080dbc0c04020201af00db86e020c6708310050418be1a821ca8808bc33a409f5057f8fc08183c0afe07810e88811aa07d7030101308210407d60f8103c0829840b2203810eb080e44022d055383708154a0c57026101f5806de1f02056100db4189e04c21ad107c08350400820e510640876641961060f8180801043f020f8103c086e041702060f00804188e1b320598830fc25c413321ba0830dc714418a2004107c8801441c8106178e48833a40b8506138291829a412520e21015082a441a5203d3026140e3e071e1c9082f9c174c080e05df0640817fc3a9205f28307c0e44070105f783908278403c20a690f70878a41bd20e9882f7c35440de20ce101088066418521e990dd0417ce0be61ce90e48817bc0bed05f382f98724419d203db02e1813ec016e0e210088817bc023d05f3854082a441c420c0102f940f6e07b607208305c3e041b1106078e98875040c070d410058417fe0d2203d302fdc30040e020d29071083c0405420ca10294824a4016e052282fbc2a0415220e2106008278403c21ee1074c873a40be7008b034c802aa0bdf0201054081c841bd21e2900b0829a412520c41071080a840d320a9106948000439d21c9082f5c6ca435320a9882f1c178c150105e7854081b841b2205e3814c87864188105df8e4c832640932) (ReplayFast.packedGroup 6 0x9490ee083e041a8207810fe486ac4098202610558810840f82046103e5826143961083f867083be43c21066783908199c107e1d2902c780f4c18020d29071080a84090a0a9104948213e3d321e2903b486ae2107f083f04274215e18d21ae903708370405be08538e648083e0c5e1cd08427c08040e421c110534878a4109e020f0e4882d6418520585067080844054201990378836143d3208a106028124a109f0d2102d582284025200a08333c08040e420fc903e48172403920ec90ec2874840b5206670178833c41b0a0ce10150806640b0a03e78f4c815c20ccf0301017c831a40dc21aa106e080b7c00821cd10fc083e041a8207810260809841562042103e08127c138208c904c280614055e084b81cc875443961078383c1820fc14021c010e088198c109604110780818240c22066700d081f6e1c2208e103fc82f840801084b8ee08228410960f010f42878420cc7066305004212e1a4206090742818441095083b85348083e040207210f148111c0ed2068506028083c1141047f841f81e4e392203bb027d41e0e14020d2102908248438e204e10308833841e020ef9020881e0a0f170a01069087a4406c21b8903c5814841242012104008788438e206210308838841e020c01021480f4c0f25078b810081c840f160fa103d080c8435720827822987164104d078b850081e2c06521d29023f820ec1c421c010e0881f6c07ce04010e2c8042a0fb70611007d83c040fb5084b8050816843e4207a30790871c208ff07210e908022c0b1e0c01069483884054202910494811fa0f17078b0e908210e0f26078785ac81e1c1851078b83c58210c38b2045303c94211e17c20e108421c209c0f25083f8710820ee02220ca103c140eee0e4207690d428228407761fe083c5c1e2c0d25079383c987242104f0a0105488114c1c42082683c9c2ba40f250837843481ee4150a0d008419c3ae41901082f82d58184a1057030104c080a14390a0c848413c7ca406cd08238f4c838840909079382e1813ec3b820e21008887842050f02870e204205e35c206e104424087e1d72021e840fc14dc0c41081b871087004095d07df80428270210170389006080c24196106bf8500834840e4206bf07bc877643f921e2903f3836820d7f0d21039081afc03420da10f828388404220a6904088202c3c5106bf8500808041a42072102d083c140d7e1fc906d081c141c420ce10600874140c5209e100f08241414d21ce1077c83c643c5207df004783ce40a0a1b05018281fe4103507df810087fa4160a07df0f0841afe14020201069081c8407be05d9046c81afc103e0817000087fa40f260e210e008100404d21e11077c8338404620638840bc205c1801081f879c80c14102e1d04835fc2804040207f9068281afc0a0a079307108278403c20905078c8206e1dc201050f7041afe0d7e1e05040bc38840f2503df869080f7c0e4108138780814a20e871e7103a187242101f0b1907024202e0bb208d9031c4201e1b821aa10401c2d041c8207ff8343810820ff70a01010081814140a02050f6c41fde350200630f20801043f020f8103c0809840842031b836080c6c11a21c4083f9c6a84380907ef85008348419420411071083c0438220609005083de43f9107eb860287a6207870f8106a080984016203c283f3c388414d107e38d50878820fbf1fc905708182414520f01020281f6e082208a083ebc3ce436a107d38d4082a04168206c10dd882e841d120805001741f3e168206c10dd882e84095507cb82d48127a0e1f070f0e4841f1e158200050e4441f0e14021ff907fc81fe437f1045f8540801043f020f8103c0809840842045f062041efe11420bf9047041eee12a20e3904fc878e20a370a010e1c8146c07f21df90200837e41e320a1883dbc3f64080106d7878c80bc41fb206d683d9c17e4391107af8710870020cc71f29033141dde0eee0e1083d5c2804141201f883d3c28c413f21f7100fc41e8e140201a10504838220f3f0a01020083a840605079b83dc818e43c72029101f8838841e020c0102788023c0f2f1ef9017841b5e0dae040083c9c0a440c71078f81058145a0f170cf10d7881e1e19c20211077c81bc40f071e110ee040e3e17e2038f04ec41dfe3e821f3083bdc188415221c7103bbc1be40ae107738d7c8100208770af90e2041dae12621c408181c0c0c140106f3836780be406521d2906f8873e419f204f9047c81bcc3b820ca10710830040ed6069b8e9c81a6a0ed70a0103b5868e401f20d79021d41dae0ed6076f85ec8272407b203d283b5c28040ec6056781bc8048419b21d79000141d8e0ec60ec9021d41bce04020721021881bcc3f721bc905e480f243b9205c904e48072402421ec907dc83b240d921ac902b3877c20de70a01069081bcc0e371f7907bc81de437b20bd901ec8776436f203d30600838843e2209110e5080d6415220ca10ee88286416320de9025b8796407720619038d86ae20de70a01037981a5e16f203790400830e419b21d7900018388406b20ca1034b828641bd204b68379c1bcc1af21d39021d41bce1a42072103b18176411b2057904bc8356402f21e79073c819e434f20339004781bcc18020a79071083384052205d107c486e243fb206a103b5806ec3d2209d883b5c75840cae1e6103b3c3f4402710763821d815de04f21c7902bb41d7e1c420c00821dc10ec0eb70c79023c86b2410f20576821dc2804040207210351801e43f721bc905e480f243b920dc902e4807243d920fb90ef88159c3b8202f701c1832841aa204110710833841e021c1102a8875640c12061101f8810ec0eaf0ee9037481ee409021a610fd081d4c0e97034b041c87f2414a20060821dc10ec06c2074a821dc74840ea60481035081d1a0e97072b03a541d4e14020d21033381d4c08021f29021d806820ea70a010e2c80f8437720e1105dc80ee20e970d2103a5876e40e9f01e7018f41d2e3a421fd10ff080adc0902074780648054a056f0d210050836e40b7208e10f9480ada0e57)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96f84b781c8212c7072104b18388412df0a9104ab4258e14020d21060081a94354a1f590e08802dc1ef207790dbc82a9412c600e3010081c8416b20429067083c0439c202a50e5c878a415d21eb9046b800040e4a01450e5283294094a1bf8846bc19a4114a0ae084b1c080411c607250000819a401c60b590214833841e021ce1047882b84014a067084afc280404020d21059280c940c0a0a050050825ac1c3100eb8500808041a42036900758257c12c608d7059280c940c0a0a050f6c802843e4a096b811f8704211af08d704b3c2ea43c41096386f882ea4083108d7846b82ea41e4908d7810083484014204730e08814a439220e2107808153c10520d71038087bc411ad095f810083484124a06d906ec822041be21ef10050811cc11c61c11029481c941c420f0106b881c0411ad00eb8538824ce0a9e1aa10d924256e0e42095b0499878a415d21eb90e4882d6408520ce107808304407e200ea83bfc23040182077e84adc280404020721059280c94140a1d2502398252c11f209578e488254e15d21e2884a7c0d0439820f810700813041982045684a5c1c843c520947857487ae43fc20943829c81b6e0db60290849fc348414d21b1905948388419c20f010650834940a5208a10050824ee00221f210ffc424de14020d2104908149436b109338390823e407a60c010497c388405221fe10495c7ae43c510927839082a441c420a69012c878a415d21eb90d9486a6414b10923848f879041c82016103a0800ca123f00410fc083e040f0204c10dc082e040e25091b81b082492122f036100924244e0b16090f865081bc40b560e21010887fa40995058b8390822840b1601290485c78a414d209078594838841e020bb10148814a401dd0903865081bc41c42021106148038e39220ae9027d4207e103e1c910548810a418520e210780808443822061103788038c114108ff846d870e211f71f21000886d62103f0d2105748207c0b8608e1045087c840b1508f7869081e4c1c420ca10148822843fc2001102c5423ce182203f10477c1bc401ed08eb8f1287f8211cf086106804238e3ce2074306b882ba40a6d08df8712816a40c4908db810082c143bf21e98846bc145c000108d380188100209970c2902654233e0fa21ff1008041f7e0b5207de843bc3c0410ed052f8512814ba11970d210390877041142058b009487c843c5207e703bd4162e1a420721005080f7c3822076902c5422fe06020ed9032d80d043a821cc107c0835041c021b8101128330410420c8501c08758403121c250f44804020b2f0c2503c5401ce3622064100394231e35020301021282094004a1fc500e480e141f8a07c50de282f14078a1dc50d748231c116f1ec101d783e640a5203610780822dc0e0203d28463c34840e4208c702e3c0f4c0b1e0701069483c0405420529049480f1a118f029b02288231c104f1e9101b083e64104e05c683c1c7fa409c508c7854082604118e0f9906348013c3b8208a103c186ac434a20d9102cb835843f220dc500bd839441d8a0f8106a086e4410e21ad1036281714158a0e81062080b14138a054502fc86cc2009f0a0106908328408220e210780870043822060903088198c034200a10e3480714080203e100274165e15021dc1045086ac434a20d610fc8805ec1ca21ec5076283e041a8207810dc880d0410e21ad1036286b14158a0e81062080b14130a06c107448165a118f1db9045d80d4404020c690d50878241b2208af04638770419420d51071083384180209e10eac80d143cb21fe9045f80002118f0d210461829a416521cc5071083c0404220da10e5080d64194205290662822840142034502d0804a4117e053f83d1812dc0a7d08af8540821c415620f8106a08098439a208ae8461c1c8413021ab10740878a4130a0545026286cc4116208c507c086e440082034100628017a117f0a8107348310404c20f81002080b3a11771c51063486a843c1208ba83c1c2a0413021dc1045086ac434a203ef043887d141e8a0f81070080984018208b103a287cc41e6202d103988310436620ba10da2874c205370e45014d81e0a116f1c51021887b041a9203af07cc870440a520e210780873c406b20a91038082d1435d20c690d5081e0c08a21e0901a2822cc3a8a08b7045dc390439a20d410558835140f6203ef02a282512116f0201054080d441b220e0503f486ac43fd203df0000839a4028a0c410178809843c8a0f81043883a0211670a8104e0801fc0c9207c106c883e040f0202610fc0822be188208ab8d20879020f070683072241e2e1b62078b0dc481e0a114f06450e4441e0e3a9207828451c2b441b020cb0809dc2d040d820ba1009d4227e348a1b30844dc0ac4112f0ba104454224e0e421e290f08829a41c4201108447c7704194206f107108084435e205c3032c80bc40bde1ef902234222e148a1d3080f7c07bc0489029f814f80782110f039900804220e06021c51046482704030a050102044192e130208b10e228192a029f014f024d421fe3542084b81808714418d21ae903708370405be00410e6887e041f020d4103c08130404c20ab1021081f04188a049f046482704130a018504258102210f704450439c02141191044381808260403020845002287a043f0a0f850221417be040206f102f78084435e20c29043980bc210ef0201027881e14085202f103f586e820d170f810345421ce180a1ba08437c6a04150204c1013082e24388207c70620421ae370a0e3905a0417ce0682042107c081e0404c21f810640837840be50867869083684194201a102d08228210c7010101cc872c210bf02b106204216e060202f9063481b8435420dc1016f8010439a21f8107c0835040f0204c1013086e041562042103e082704119207cb00c2826141096010083c1c08040e42078307d081e840f0e1ab88333c061411910783850081e0c0cce0b8501c28048419b21d790f108210c05f203290e94873e400060e21063481b8435420dc1016f830c41b420ca10020873443f02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f8d40809fc06010a7785008080415020291011880fc410220e21067083c0404221c01060081364085204110508815c4392208a104cc8694410520001034c87fa4182a0a77051580d841a721c71026182c541e521c150064829ea145700c90515829cc1a721c150543c2fe438e107bf8f0480fca14ff1ae9053f83f8404020291011880fc410220e21067083c0404220c0105a88241439c204d9077c810a408220a110047815c4392208a10ee081a643fd20b05060282664182a1e11006481efc1a72036105154095e14fe02568541c00cc10a700f30d708214a14ff0fe10259c0fc41e02042902594095e14020201054083f840522023101f8820441c420ce107808084438020c0105a88241439c204d9077c810a408220a110047815c4392208a10ee081a643fd20b0506028266434a21e11060a8095c14de0d39006486ba414ee1c71058a82fe41e121c15053dc100401e61ae10048801041f0202610754821bc18820315068a429de14021d150790429ce150200f30d70801043f02006307c081e0404c20ea90210831040d8204970de08345214df1a8105408044c06c21b8102c882e441f0207810dc880d0410820791024d8277e188206c105a082b0406450257806486ba40f7e0a53069c41efe14020a810470838440f7e0f210e0a83c6401220be100798145415c20041048a810141f0201150130821bc04ae0138818dc0c6c3501052f82978280214bf1ef1052f4233e06020a5b02e780dcc119e1d6082e7c298417020f8103c0809843f0205ce852fc297c14cd08d38e1c8234c13bd0a6b878486fe20417020b05004299e1402020105f8818e4071e029101f8823941c420f01015087004180206290f0a8241409e2041100728023c11421dc10282873a416d20e15078c80bc43ce20e1905288100400520615050a8085214bf00c903c7834e403520ba9052f807a4080e0a638130821041f0207810530811040b22011303894297e04021a3101c780a44046203f102f08388419c20f010e0a824140aa204f10214810443c1205710450817a4180a1fe9078c827e405e20c15020a878e414860139040a8248a0f1f05f103c7868c203270a010f38838443ae2019283c7c2804052203f10472838841e0202a10e00810a401ca078e852dc6e040b220a5787c081e040082084102e74294e1b820a428527c366400290a4b8fd8872c2148f1b690ff04290e350200c905d48044c3702059105c883e040f021b910020821040f220407051fc390400f60a32851dc010407fe0f810ff283f92146f1a810634839043c820c610610871020bb70dc10464819240f820f8103c0809843f0205da8519c290438810a2f837080b7c0fca07b08455c22ac15010a0b8500834841ef21f390dbc82a941bb21be505f2822e43df2006102a88338407ca1de505ac8282a14570a0f02d483704097e0a41003f4289e3502030101b987584144703910388809ea143f1b890704410ee1482043a8455c19240f820f8103c0809843f020c410203822aa14370a0f06e0819240f820f8103c0809843f020407072082904097d0a1782038205a10cf0e2104334110e1bca030102f28279403ca1ee502214237e35020a81062c83b9411bd0a13810081c8414261c9102b8823dc0d0a0c05005b80edc05e10a13839082a4408520c29071083c0404221c1101f881bc4016e1fe10db48228213371e0904cd4283e1b8204f28505c72e40a2d0a07871083c04085207928251c37040b5206e104e0801fc094606488501c6a04060200c901b9827fe3ac21ff107f88156a0b5f0a690594838841e0206510372816ba13f70f890da0427de0e421e29053482ca41c420f01029480ebc10ce03de8311c6b940c4509f385408098417121c890620427be1502026106c48310413e207488243c1c84090e1c908249c3014092604fa838bc1c5c0ce109eb8f6c815a40ff508d38500879c40ce20ae504694193e1052064e84f3c6a8413c7054f04924277e05ca03f88283c080439ca0506828dc146c3d3109db85b083c9213a7067104e9879c213af1e9906724274e1402040f0392810043752008a84e7c1c840c66052902df83c041652095284e5c1a843be109c7840080c84012603ab03194270e3fd205708361c1b0c067109bf86ec81a843d49073b839d86a02137702110f82426de1ac2081684d9c21a410c204e484d7c79c40a2e0b690000426ae0dc21cb084d3c1d4434e209a38ff0879c411ca02a100724267e03521a71047141c7e0e3e1a8084cdc11141f81099786b08046209571a81054081b0416820c090068812aa12df1a81054080c043eca0f6503b286d9438320b6501b28062401920dc1003f819240482032682dfc70440a520e21078082a440e0205be8355c6d640a721d710dfc4110e08860fa88075c280404020d2104ad810c43712096105b0803ac12c609738194874a41be21cf9027c825cc00020c01053c81c041c420ce1078087c4412221d650692814a412fe00a10490814943af204e306b2824dc0ea2056484bfc28041a420f7903bc86de403a509738500808040e420b250192828143a4a00b706e8833841a4a09730495814e212c70a0103908258c12fe06ab059280c9412dd06ab83908261c0d56095684c9c259402ca0b8501c2879941cca06650f108220434ca0a65077480d840b5207df0324809941f020d41013087194044a049b063283894131f1bb105d0804fa0d570721054882d6408520e21067083c0408ca0c010fac80964182203f10355817de12a607210495824da0d570a01069081c841306086507bc81de400ca1fa507d281e94374a0ba501d282a941bb206ab0493878a415d21eb9072c8247c0bee0145052c876943ba20da507148262e37c209d882fbc080400020669046b877440b4a03c10d74817dc134a00f300d24261e12221ce107108338416b200e284c1c25bc0e41097f839087a941d4a096f82398255a12c70a01069081c843de2095f04b1824840a4a096f071087d6412a6097b8dac825de3d7204fa84b9c254c0e41) (ReplayFast.packedGroup 6 0x4c1066a83e041a6204d4858fc0c040f5e1db9058f81a4c152e1cf1071087004058e1df10d7481bec06c20f5501b580dea163f0301017c837c439f21df1037d83d54163e1e91018f41bee0dfe0f8101a081c0c15ee1ad10420835040f021a490faa81bea0e071b09038183922163f0d2103ca87f84052203f1071083c043822041100508228434a202d70db0801041ec20f8106b080304196107af8d4082a0406021c510e9082c2c3be207af017c815cc19aa1d510f68813541a6208d5044a83e041a820e010260809843b120d8902a087304151202b307ca8082411a21a890620871041662014082b9c0c0438a200d50157834c41eaa057283d7c1a4c152e1cf103d78198a161f0c25033f82c3c11fe0b1f0591c0be409360b030ef8419fe06d2012b0e9087f44139609a386f881cec36120e4906a08380434921e010544821241f2a079502688268a025701130095819fa163f0b0f047f82c7c04d701130dc082e441f021b9101a081e4415ee026b0ef842c7e3a420153058dc7f4439f206930e78833c409e21af10479c388419c20f0101088704411e50b17807082f0403820761052187482161f0e9103aa86c041de20e61047f8101c02a6012382c08044c1a221b8100bb83e04024508ff81808714404c21ad1042083e041a8207810530834c434921f5502c887604151201130ea8821241eaa1e308579c27fc15e61d2100e08398411fd0b138ef882c2e1be20b02847fc758414c204b1066083e041a820e01026083624116200b100ec87304080e01530469c73e40eaa08d3054082d8416061df1018d823fc161602290620808241f2a1b5505ca42c2e05de0e3905ca40bbe35020a810d448082411a20c410e2081fc43a020b550e9880d4406aa1d550177423fe1502098107988355413e21b31062080344172a055504aa8055211a71fa10469877c406361e9103f082d840d261cf1067886bc41b0a0e2106708084405421c0100cc819540de2058502978770411fe05708469c17c43caa0e550349873c409e21af1071083c0404221c0104788195411a50af38579877c41be20407057f8195c14c204b105c083e041a820781026082e2401821d8906c486e041162054105588076434aa0d450fc08295416060e910d4886c041de20e61031d82fc4161608690430809541626030104c08714402020b0f0d4080c0418c20d9105838710413de07410e2a8085a16271a8105408260406920c55022a874043f2a08550eca86cc438820c41002a81d040ee21c888587c72c43f2a09448583c6a0415020c6106c8871040ee20c408585c280435020a89037f83e540f2a04d1058587f84052208e5071080a84380200e5058342c2e14021a81005b8704409420e210150835c415420b078f388386412a20a51020083b443882039b83888318407350b03813580ede3de200b701db81a4a04d71ef1013542bce09360af2857fc7d8417820f6103b08173c15f700a70eb042bde06c2031a84ffc6a0406020261042083e040f020a6102208164413fe03808053c7984014d0af38579813041f020a61032b42bce06c2031b0e60838041982065680c5c0c0407021d61022b81f443fe2018a8365c082c0a5e06cb0ef8420de350208610ec083fc438820c09041b86e5417290aef8e088041c1c420f2903108238215d71ef10ff042b9e3de21a30847dc23ec1a410ae384818228408ce1c91039082ba4121508f78239823da135f09af010042a5e3a920a96856fc107c0e4105db8d4080c043eca0f6502ed80e5215b71d9501d34176e0bb60b64856bc6b84158e00f3003187e0408be078106ca81084063505db863486a840bb50ad386f482282159f054900a042b2e3502002f054042b1e04c20ac307c08318400820e408561c6a0404c2084107c081e04008204410f2082afe0c821c40855dc05440201044382ca8110a156f1fc900d0820e4068d021b85408010439a20f8106a0809841562021b062042ace17e209948557c0654028108c785388165c118d0aab86b082212154f0c6906c881ec215470da1030482a7e1c420f010e08829a4082203ca8227c0c0413021b810458804043d2a1b30850bc21c415620f8106a08098439a20a1680fdc34843c2200a100fd80442107705a9043f4124e04020493039042a5e14020d21054b83de4017209c901ec812cc13410a97854b820ec0f12044e854dc3a5411350a97804981e2408a5083b83c4820ea089f0d210349873c409e21af1071083c0404221c11022742a4e36c208a080f9c138c39210a7b8ea083504044904b386d0818241c420f010534810a40822048782438228213ef09030450420ee0e42045302b887244107609f7035fc38840ed200de836bc34840e4206950d4a82a540bb208d902bc86c841642097906ac805e43cf20e79033c869e4052a1c95064a829fc0f370c2503cd81b5c0f1206390ea481afa0daf0201024a875240f1206d7031c41e6e06d21d4903cd81e240965079b83c481e6c14f6033883cdc1e6c03e60201031c80a44046203f10710833841e021c01060081544085206630000815c41a720971060287fa435d20c1503dd816a41b820b410ea0873041a820e01011282084112a0883000a41b5e140202010148808c407e208110710833841e0202110e0082414012a04f10214810443e0a1c91045087f24034205050e7481b5a151f0609030881f6e3f9201a103ed828020d7f0201014880fc41c420f01060081afc000101f3831c80a441c421c01033180d841a71079b850081ee40dd2079b031c878e402721f150148807cc1c420f1505048700416a20401044483fe2096704b3031c42a2e140208f1030481dce0ce21e710fe4806843ee20772822dc08041ae20a91022d41afe040204f10214810440ae208a10ee0830140d7e02f0853dc0b1c38020e21014883f8214ef09990e44429fe3fb20a5f012bc0ce41dd206c30ea48095c14fe0a77038a8126c04c2084101f583e040f021b150530811040b2203810eb08118404fe1e390714828ae0fc201f2853bc29dc1fc1))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16505c2879941cca0c35033282f4c110200c905d480a7c34ca01f3054882d6408520e21067083c0418021d590478819c43ce208cf04cf810d2119f0201040c81c94000205e9045c80294106a07e90467829921337003504cd42f4e07421b89045042f2e03e606ef850082a4416b204290710833841e020c0104f08078409b21d590608823c40ce21e710471801943f4a0fa503d286e94174a03a50dbc82f0c01920ba9037780694068a0bca85e7c247c05a50bcb81008267c0e4a1fd5000082064117205e9005283fa417ca07e905db826920ddf020104cf81c940bc21fd500008206413fe08b9020382f9403160b8103c087e040dde1ee104d283a641b820de10f2041bbe0a8e1be10f5c81bba17670a01057282eca053f05e1028780a7c08710bc786b88145a17870a01069083de401720dd901d083f52172f0da1030487c141c420f01010883004172d0bbf8dc0816441f0207810217c01041082040701694238e11c6072504d4807cc140202010548810a41c420f010e008300411e2042f0200407ce01c60e2106b88145c03e50b93879282e4c11c50387805081f543c51045385c88296c37220791039d42ebe175e045302df42e4e1a420b9302df82eae01960b4a85c9c2ba43c4a03db05a541d7e0522075f05c94114e07420baf0229870440a520e210780835c40e0209ae83a1c2aa41f02078100398166e09821f810e2082cc41c810b4b805b87f82175f03a101d782a5a107f0a01041f830040e020e210780835c43942062105488116c3e0206710f3882ebc0ae21c9105a58273c1c2208e107b8875c408010b4b850086de4169601f102cd83c82107f0a0105cd82ebc107e1b7903a182eac070d0bbb83f382a4217570bab05a5c145411c50bab8390807c4175609af05a582a4217571de50478833841e0204d90214815c43fd20f2083a1c72440e860a910710829a404b20b6105d542ede019208ce85d5c238411421bd505d542ece04020bd502d242eae0e4203d5052c878a2107f083f04e7872441c220bab047042ebe14020d2102908248403e1083f84e78384411c208a1024883a441756057104d781be4107e1de485d5c280415220b5902148388419c20f010e008136411e2067100c982e8e1ee20f2085cfc1c8411c20b9f03b482fe417450b9f83a180f543fc10ba786908273c11c20ba70f9082fe4173d0ba7869081c8411c21f2105cf81da417470f190482838841ae20a9104d742e7e1a4205bf005042e6e0c220a11078080844172f04290eea82dba172703f1047283c0405420429007282dba171f05a904534087e3502091f01f58031c14c204b105c083e041a82078102608150401621eb1010f871040e82056106408191c044e085100bd4087e0e22021e85c5c08043fd200a50f2c42e1e1cd2000085c1c210407d6078102c88044a16ff066305bb412ae129e018b04ff82984017604aa85bdc37540cc10aab87c482aaa16ef01c10f6082a5a16e70ca1020881bc41c420f0101088300411e20c2905b7c26bc39210b6b8105826ba151f1ec1033182a3a16cf030102d480d841c720b4101a08750439820f8106a08380409821b8100ec82084112a063704648220c030a02af0ea88740216c70a5102ea4117e35d207b9022f8790216bf0a530df282d6e3ac2027f01c04295e09820a5702204229e35020a810180807a43dd2081900798010439a21f8107c0835040f0204c104ea80984171205410e5481f0416221b1100ea871043daa0101052080f4402820ed505b881b5418820d61045341a1e0d0e00f285abc22e40e6d038781c380802108f0a0100fc81eac108d0187869082004030e009285a9c6b5436b10b4f8f1481c8216970e2105348254a14270d210390802840a520f0105948284c3c510b478780810a401c50b4385b087882167f0dd905d48276a060f0d3905d487f62043705f104e740b0e35020a8104c08714418a2057f04ff8195c080e0a61025882e041f020d4103c0813043b120d89037f82ac414aa0ad5054483e54160e0c810d608058438820c41038880ac439620255016a87e5439a907a783d382802134702010ff48268a010f02010030817a4134703df0eb480002161f02010390801e41f9207c90de482f2407921dc906e482724024206c90ec287e840fc20b0f04d182d8437121d21024082ea415e509a384d18021c184a0b2f0ef882cdc35d202e30e9086a84058502e3869087f4404ce0663054783c04082208a1059d83884382200a1000887c843fc208e104088084414210b3b86d0818840fb5026786908700415420e21015083284052204a1013340b0e05861d49059d40b0e3cc202c2859dc34841de20b3b026081c0c1f020795002087f84052202e301f842cee14021a8105408348416760f810130876241b1206ff054481e541f2a1fe1010482344052203f104088310438820e21078080844166200910e008704408221f050200802843b8208a1018186ac434a202d702308086c0efd0b3b8d4080d04167603070e2042cee11a2041a8183c0d84060d0b378fb0807041ec21d210d5086ba41667036103df4021e09020af30419c20cc03820ba90e90420ce161609ca84d1c0e8409020ef1073082bcc06d209cb05f88268a161f0301021882c9c161e1e6106c0820cc074200868419c2c7c16161df104198021e1cc204808419c6a04150203010e2883094055e1d510f6886ba4058604d5069882354188a0f8106a081e040982026102a087e041e821c410137820cc02c2008700a042c9e03820b170e908120407420b2f0ef886a84164d0b2f86f882fc40d261cf1027882cae1c420f010e0082a2e058e0a8a8593c6ba401b600410fc083e040f0204c1013080dea161f0ef105874206e39f20693054b8206c39e1037b821082bda163f0369058f804ac09020a9706f886a843be10b1f8585877c413960b1e81b5c38841e021c1103088042a163f03010e2881c7c09820f8106988135419aa00d48587c0c0438a20b0f024080e84163e057381b482a5c1be21df10d5081c7c0ae6) (ReplayFast.packedGroup 6 0x5f307748032435d201bb064581a1e3e6a0475071c82d040c2604210343821d219170aaf003a821843b0208f704e8839841e690aaf837082abc1c7208f704e8836540c261fb50d708322c15ad061381c98184a155f1a81054082d0406821d41021083e041a8207810260809840a8200b10fc082a6c19020c410610871040e220aae82f9c190c18f61db50dcc8277c0be60c8f862d8130a0be71ae9063481b84131e05f3043542f5e17ae0b7e8645c69040fed09df8d4082a043b6a1b9907da86b8435d20c69001b82b1c00c61cd10fc0835040f0200b1021082a6c13bd0c8785608710219070721062d80e4c39221dc1045081da411250c7f83f0823da18f70a35047b4121e07d2065503da83884042202a10534830a4376a0486863bc1194176a0e21067082a4419421b190243431ce14021de90e1c87c2407690c6f87a880c6209970ca1037883884042204ca8635c0da4152e09e2849dc1da4114105238690822840a460adf049d83c62078f0d2101e381c82185f1a8105408390400c600410e2083e0438c2070a84c7c319c10761db4826dc208409b6098e862dc2a4418520e210108829a40de205228035c7e0400d608c88321c1e2411ed081f81288207a131f098f05a0402ae35020a810180801bc18660c43063187d941eca0b6500c4837040c9207c107c081e0404c21f810203839043c82024100554204e102603ae8631c286c096a0c1505328269437320761045a802d407420c630321803843ec20c5b061782aa411560c4e8321c190c37120c6783c48317a0c8702f906f880f4c132a07bf02fd8126218c70a3500f48316c18c603d3032180f3a18c70643062fc752411ed0c5b8d40803843ec20c2f02cdc313c00e6064903e0822ac1f02078102cd4305e3e020529060b4310e35020a8104c083ad418b20459077281ad43f4a05c905c286ad402f20db5031280e840b520a0f03248099410420f8106a083804116202250e608237c190a0d9902da86cc4098a0c43051a807a4136a005906298315e37120bf10d184314e0e42082f82a180a4218870a01032d837c40ad21b8905f8868c405220811047283884042202a10e0087c1401ca02c703b94051e184a00c90037830dc0d6f1a81018081094104a0fc5035b81e6200df1a81054080a04390201b506e08283c00de0118861bc6a0415020c33061b87ad41d6a0c59077281ad43f4a05c905c286ad402f2062502d48283c0c92026503e08208435b20f8106a081e041c021b910dc080894156a1f810e6082b6411be0c8504b883664028e02b50fb08310c03d20ee9016f80164196a0df105f883a44105d0c43818080e040cb61c2506f882fc4396a082f043083a441969014780a3807a405a50147818080e043ac21c2500a3430de35020c37025a8305414ca09a505b281d84116a00b5062181d0e09321e090627819240f82074304554313e3502030104e083f043852034900ea86c44012d0c4b877486ba40f7d0c438fb08310c1d2206910d4887cd418960721062782e0c018e0407005182acc0dce0a910214838841e021c11053480fc412560b4a8627c3ba410320ab3079a8313c39220ce9008b8388417b61b6101ef4313e1a420a910214838841e021c1101f88081c16950c4382fd80f4c18860a35077482acc187e08f68417c157c105d0c4b805b870441c420a9103734310e18861d49061f4310e3a920c43053083e0404c2040700dd82654188f1ef1047b4310e0cae0f3504e8823da0c2f08a101c9c1bc407260616861fc02dc12c205bf067480f7a18771a810324820841f020e010260873040d820b4100c880c8a186f0dc1050d8283c0c9207c107c081e0404c21f8102038790402c2096e8619c0c040e6a1b35050d82cd2182f03af060b430be14360498835bc1adc141d0c2b85f88309e12c20c238e4882ba407bd044384c080cd408850c1f8540826043a6a0d35029a8239c1269010b81058042a1837064100ff4305e058e0a968609c208c3d321c9100cc8338416b1082384118111a181f044304c04302e3e1201348603c040436621e3503254300e3de209d885fdc2fec0e41024f87108093a17f70c0106948388405420ca1049482fea17ff07210548830a41c420211053481bc417f709ef0f1441dae350204c100d881daa17ef0a01069087de41ef200b90f9c80194074a1b79055282fac17ee0733006482f8a0e670a35040c86f943faa0be5039187be40e650be38390878a43de20721071a82d841e4a1cb9037782ea436d20f6906f483f44034a0bd30fea42c1e3532063485fbc1c841cb21e2905fb82c1c346a0e91002b82f8a17ef0a35040c87f8434b21fd48583c2fcc3de20b0684f7c70d4365208a08583c1c843fc21a5903ca86da43faa0bb3024883bc41cc203690d5880b0c07d600c704348218414c21cb107c08364409820b0704f7426ae13560bf3843882ac41f020d41026086e040962073b051342fbe176608a103aa872e217a71e0906b0827fc123e0bd285f5c1c8408621e290f7882f9e3d721fe085f1c2bac0e421b690450812441d221e1085efc05dc3b010bdb808883284023d0bd78390870043e020e21078082a441652095683c1c15c40f061c908467c2a040e420981060082d4414d21e29026286cc40a8a0255016883bc418821fd5034c81c8a03e70a0106908148412421c7085d9c7bc41765029f87108038a177f072504148329217670b73041f81d7c172e0bb305c9c788417250bb385d9810be10ca0385047142ece179604310450808d4386a03a103aa82ecc00ca1fa507d281e94374a0ba501d282f0c14a6012b0089826943702059107c081e043fc2004104208101c05a601a50f5c8151a17670bb304718259402ca0b850f3283994186a066504408294c02560113053286e040b22063f07c081e04085e1a6485d9c28041a420a910214838841e02046500f0823c43ce20bb30471825941242055900b282e143cca0e65061a819941102012b02d88044c177e1a6485e9c101c3c810bcb850083484179609650290824840ab2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bf067d8699414ca06f302b5c0f043b4a0b19021c806e40fd10d0f8dc48220435d2080d01b08343c1a06097102b58258c13270a69071082a4413250d0382b882a441c4201e1053481efc1a061a6484c9c72440dce0ae90414812dc13250d0f8748815ae0ad60b0c8685c76e416850d078392835921a0707210357878a43b4a0ce9021c4172e39f205ca867fc19643c510cfb86e080fca19af1c090030428fe147e1a808543c1c843fa203930450837a43c520a690710872840c420a91079082a1c392100778d408283c1b8200768167c6b84059d0cf384818232a19ef0a810edc833dc19e6030d066b8743219ef0a8106868335c0a190cf382f9824341ad20c9f04ca8370419de0c6786338249208771a8105408043434821e0d04f9810ec19910cef85218051a18170c0b0500433ae18d20a3682ebc09040bad05f3864f817ca19cf02410303c2e84148a080705a0802a40c0d0ce3866b8336c19bf0c9f07e24336e1b6205f2830fc3e2405a50cb38706830320be71d4902f98240c08ce00eb0483c2284120e00e2866bc6a0415020cd7003dc183405021c8100f28283406ea1ae9003d83704199200410fc083e040f021b8103e08283c02260c6705ba401ee193e01b480bfc7aa43da2017e866bc6a0415020cd7042bc7ad418b20459077287b94366a0c190d74826d406821d410e6083e041a820e010dc08089410420895042b8333e1b820882842bc327c0c49088382d48283c190a011304414335e15020981066b8223e041a1c0d004c86ba4193e02990447816a414f60e3900ba8752418fd0aa387fa87ec41819062f863480b7c0dc21cd1031781b52111f0a35077481ee40dd2097500ba81034111e1ab10551816a410ae05748309c088c1d5102878d40804cc02261e4105c881904050d00778041801dc09ad0cd784068335c38321f190d74832ec0c250443846880824159506138ea48244c0c260643044c823dc3a321b2504e88168c35c200c903fb8003219af1a8101808335c3eca0f650ffa81aec35d208c9032481f0410420f8103c08380404c21f810e60832ec0d820b4107c48016a19af1ae9065f8335c1b620443065d8333c196f0cb7003d832cc1931007b8d4082a04060205a9026d8283c11920a6f00c280abc08ce1d510fd8800fc092e03410ea0810841f020d4103c08130404c20b890ff2872a43f021c410620801ec1fca00210fe0877d41fea061f0e444125e350206c1024b87f043612068906a082922007f0a410dd8800fa196f0cb303fa4333e13020ccf0539c6fd414e5019f8d40816a409b608c90d888125c38821d410dd883504044a0c848539c75240c860903023382fd411421c9100648694413320a728667c334c3a9206430667879d219a70cd304c780f3c060205a9026d81f7c119201d50d8880abc1986050101fa877d40152019f0520800ea033f1a81010082a0413021c41056581304361204410724839a434820f8106a081e041c020001002080d041bea05f504fa807d43dea0ef50334833240d820b4103118319406a20d19010482544366206f50d7a825c43f320af50d2880bd4033e08a08669c294c1935003b81808136c376207df046482d0414de01d5001d87544055d0cd7864f8110c166a0cd70669832da19af0ee9063386e6219a71d49032186e64199f00c9009980b4a19971a81026083aa4084d0cc78dd8870a411060c848661c6a040602009b00318710437621c2905a08232406821d4100ea83e041a8201010e32808940a020c650642432fe1b821e09065b432ee146a0c5e865bc327c09320cb3862d81b9a0d770dc10f0482d940d761a74851dc290414760e40843bc19240f820f8103c08130404c21f81051b41afe1b8202c90520801ae00d60e4080ebc2804080201d704a442a8e1a420aa300a480f7c014206bf032c821dc0a510c6b85008024437620a4100ca810040282046101814329e194e0c6a835fc34840e4200a101ef81afc38210caf86a082352195703010ea887b4402810ca781b482a5c12650acf863082b3a15470aa30e04838220b371a810f048166a19471e09062740dce06e60a6105c0833041f0207810700809843f021cc1002f4327e3a920912864dc03241895058780d48311a146f0a810720828dc0b0d0a238dc082b64350203010eb08288c07010c9783078265a177f0bbf0000411fe041608e083c3c1e1c3de2047e8649c2a0413020f3101588151418821b3102fc87e6210bf1a810260803043882056106584001e35020a81062c811640c4a0cb5015a86ba418d209b703ffc1ffc1729083781b0873d2190f1a81067a80654190e0b9484d5c0c0410d20861071c826ac39620871055881dd41f020d4103c0813043a8204b10dba87604106e0d810003417ce35020a81060f817cc0b570281027a823d4036a00f5063d816ac06d20a9702a9c1a8416e905ab82d5819d411ee0c7f04e887dd41eea0869071c821840f620ab103ba835040f021d41025886dd410b21d810dca834020b570b7505eb80dd40b521ae90634837040b55001b8d748006a183f1a8105408316408b21d75065a831ec183e08590ea08350403b205530321836d20aa70c7f06ba821a411cd0c1f81b482a5c0d420db482f9c320c0be6080382ba80a6418f6080301b482a5c0d4209748401c6ba418d206e1063f8184c02ea1c99071c86b8410050c838641831ec183e06430f3a4307e35d20c7f049a838e416820483060f4320e06d20a970350879d20be71a810180817cc15af1f65073a82d94072a0ad7033a81a8435d206e102d586b8419061a7482d5c390439a20d410e54832a40daa1ab104b8816ac3b810a7b85a0829ec1c490ad781b282f5c0bb61c1882f9c6a04060205f30645c1094104a0025053a83f1404ea0c8b063d82a0435d20c69037082b5c3b020a61025882e0419820f8106a081e041c020261055887e043982055303d881b043782085e856bc31d417ae059707cc87a84100e0e390e3a4322e06d20a970350831d20be70c7f02f98207e06d20a97040f824ca0be7) (ReplayFast.packedGroup 6 0x1bc905e4877240b921ec907dc83b2435921b0106a580aac0246057f01698049a05571e610155418ae1502098105268726405321e0902d4818ba041f0981010780cd40c55020f8540826041706001f02f18179c149a1c9906e0816a40daa0d610107804621c0f07210701c6a143c510b4f877486f9410320b4f06fb8038a1bff072103b48047a1bf70a01010081814140a0e190f6c437de14020201039086f2407920dc90fd0869843be21b5100788100406e2006106f9c1eac0ce10b4f839086a14169e0def83a8869821bd71fb900714032e01961fe086f3c76041bc70a61025883e041a8201cf055880ac4154d0ddf8020873443f020f8106a081e043b1201d905c0813943b020e6104804376e0f220cea86ebc0b4c123e002302c0834441012017686e9c2c3c040d0dcf805081f541b9707210df0878a40fce0bb08103c3484040e1a608065c032c1a410dc7808d801021b871a81054080a04390204f500f2803d417520c810020873441f020d41006086e0415620113030787ba4130a1b41012681ec21a971b0105d48007e170604068315c0c04130208450f4081a0417520407013086b440c560f8106a0821c41ca2001f040487cc21b7f02010390871340f420c4d022686ad40f8a084d0026871e410f20b0100408024c17520a9105ac810a41c420ce1078080784182203f10ff0868c40f2a0dbf05c18101c1a950dbf869082064040e0f8c86a5c348401421be10077807441b721f8d07c6810e41de20e6103c68352c0dfd0dbb8e08812841c4202a1055082cea1b6f0a01050482f4415c1044b869080fc410220f010108810443e0a044a857dc309413960ee900648054c0297036100a5806ec15f50db38529818ea0d9f08610ec040c9e15020c8106b080584064e061a80f7c07bc34610dab85d08291414f5061386b086b840c2602da86d3c369c14e20ce306d581fce0fe60ca686d5c327c14020201075a806343d1a0e8d0346809e408f21b8d05c68701435d20dab0d4681b3c1b5f0c690f0482b1c18be0a3503c48018c0db201330675436ae00ae0ca10710829a401d71d4900754369e0b0e0d9e84f5c0da4175209eb036c41b3e1a42038d033581b3c1b4700d30650802841b460677071086d843742046503148785403c20105010a810e41d3201c50583816921b470ce9033b4338e1502098d0ec68329c19c50d9f820c804943db2005906c681634194e0cf6841dc3ad4131a018d0f4683a340d1a08b50e0287b6410761a8c8527c2554149d08f3847986e24016e0a8d004081b64068508f3847982b8a1b3707210f1486a141b2f1be107f0423ce01260a9105ac810a411e60c288535c29ac14010af3810081c8437920bc906e482bca1b271cf106c2838840542058503c94363e11f203d304ec8065e032e0c008579c761415e60480850fc1e24143d0d8b81b08136c168204df07e080d041f0204c10dc086a0406021c2901a4871041732010084d1c15c413461c9086abc355c07a50d87874880e843b690d83844880f7a1aaf0701069483c040542052904948355a1aff0bc10489435ee06020d8107aa81d221aef02c901fd80a34162102638d4082a0414860113024c86e040b220b9107c081e0437220041042081e443c820e4103208690404c50b7b81b08136c16820c4f008d80d021a870201039081054011a0d4306a38388438021e15044682d4414d20b7b06ea8075c0c120f01027880bc40cd200010f1482f5436521c8c86a3c368439e20ca106a3838221a7f0a9105ac834fc08510213810982a021ae702b107788095217af01c1012882f5a15770d210180835bc1c1204610e588028407320aba86b7c3484029200a086b5c230438920f8103c0801040882072f001b4359e13f60da9064680c221ac70f39035942cae16d20b2a86afc100406e2067086adc364404860e40816dc6b8405b50d5785e080f1c0b1d0d338385834ca1aa7051f01e94351e1a8e02f086a1c02341a85070b8540821c4142e0f810d2081c2a1a9f0f8900e78352e044602d286a3c0ba407c6048c8605c06841816061480e7c2a0404c201ce86a1c300414f207010710833841e020da102e887c040dca0dd500eb42dee111a0b5105bd4075e140201a103d1819840cc6088900eb434fe1c420ce10780870040c52088d0e70815440c120d3a844fc2a041302026104588227c18810d3b8500870241c1203030fe48100414a20bd1066b82b840632008d0514434de06d21aa105bb83e621a6706e103d8434be1ac209fa81d9c358413f600c107c080104059e088501b480d4407650d2b8dd48000207671c09071487f241b4203b303824349e150206e104db8010404860f810086805ea077f0415004680efa1a4701a905d740dce0192037281a1c14a41e020b29068f42ebe075e056905d781284068602c6868fc1c8412a605be8309c184c3d51059f8f8682eca0c9f064f02cf4270e04020d710478838841e020c0102148270c000109d381638274a1a370d3900e081b5a0dbf043b036f42cae12f60b2b04eb4303e0602098102f28279403020845002287a041af201e50f7282e941d920f85020b8303a13af078502148275a1a2f1b890689802da12870d2103908176411b200d90601820a40e4a09428689c280438220dd107868388419c202110618835c41a4a070d0f3883864361a0a5106b283c243971097b824282a4413ad06df862080904148a0cc90e988190416e21c408687c343c12c70df104b1828d40dbe02010dc4822041032043503a8869c43ff21f5906928388419c20d710548829e41c32057102f48000208b70e210618872e408b509638dc487bc41102096304bd81b7e0c9e06df0683425ee12f605e105748699409f604b707108299418620e350e5c8032414ae0a5b04cf8173c1406043484bdc724415220e210fac825ea12c705710548838843eb20a6903908254c0e42092b0dac4341e10520d068687c3a940af60d0f0299c03240a650d0f868780be406521d290e7c81a4407a60003053c8388419c21f1101ac82fa406c2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6501ca869d41e8a061285cdc02843c52012905748724419f20a5886e9c374c114105238fac8241414d20522854fc2a7c01410a8f8e1883842153f0f210288871c2079703cb0534838843942062106e94213e0e421c110294838841e020485054882ca4109d07db8100836fc0fb6047f826682d3408fe1fe1014882a7c07e1047f8390811fc1942092b8710829a41255047f8690811fc0e4107db83ed87f840a960a8f0477c23dc0d261cf10678823bc35e10a8f8500808041a420721017c874a41be21cf9067c813e4151e094b8502874941572094b023fc22841b771b69000880f7a12970ca10710829a412950a8f810081c840a061fb90de482f243b9205c900e487b241f720ec90d64877c402a6026782408099c19420411071083c0438020a8e8133c34841142001100508099c0cc60dba80a9c032402a5054b810081c841f4207a10d5c82a4416b20c290477c388419c202110e088304411dd07db810081c84052203f10408838841e0202110e008704414d204f10214810443e0a0a11045082d3c05f21d2906f8873e419f204f903ed81d1e1f4207a10d5c41f6e0402072101e387ee437920bc90ee4837240b9201c90f6483ee41d921ac90ef881f6c090209cb077481d1a0fb7066303ed4054e184a09cb07748054a169f06930049823da1b7f02350e1a83a4407420755034886f54119a1a9106df82d3c0a96047f075a81ad40b921ab5060c836d417360193071087f8438020c0101f8823941e0202a10214803940ae21c9105b58045c0ff605a7002c81a84000d054b8ee4811340a960374823fc11fc168e00cd0fa681f14009a0b0100408024c064200ef054881a841c421e4d0e008082a168f0b4701e48372403921ec90e9081204360206cf04e580da406560e210e008704404160dcf0e484082e16b20429067083c0409b208f103088082a1b9f0dcf0eea808441422010a86e7c78943ce1032b8690835c4394206210470836e40656020a85a3c064c364a1d4d07cc87064380a0f4d05a3803bc14d2092901b48153c16df0e210150835c415220d2905b74064e168e07e705cd411fe350203010ff080a44046203f10408823941c420ce107808084405421c0106008066408520a1100728024c0ae21c91023f8064c084a0825001281d34031a01c90da683e6404ea011702d382dac1c8a0fc506c68358435d20d26823fc7b2401c5019381008038c07920dc90ec28748409021b0103678272c3d32036900c9811fa169f1fb904268152c3e3100ef8367803bc169e0d710478803941c420f010150829a4085208e5004982d1c3fc100ef810081c84169a034d0ea6803bc3fc2029101f8838841e020a6902148255a1ba70d21005083c843e421c708077c03bc168d02c38d4082604098200c1045887104366207410398832c2004f03010e28806dc020200270f18403be14d20b29071083c04090a0a91065082ec40522052902b887a641a4200ef0050812441b72077a85a7c280404020d2105a781814140a0d4d015c81a3439b21b8d0e02837ec1c320ee90d7480b0c168e0a690594838841e020c310310814a438620dd3047042d1e0e420b47071082a441c070e030e4842d1e382203868161c7f840522023107108338416a205510da8815341cc202270230837be10c2006104a642d3e02ee087902a5873d202ef0d2100bb80c840f52009905a781e541bde02c307108704414d20b4706e7868c205870bb10148808aa1bdf0a81039087e341bde0a690594838841e020a91065082ec40522052902b887244350a03df0077807440922000d04498151c10320ef1073080b0c096e05a3047f81bfc1cd20f810620801040c8d0def839080e1c1c0605be85a3c0fc41e020ba285a7c7f840522023101f88388419c20f01053482d3a02ef07fb00bb8152e17360e2105348152c168d0b9b869081c8415220ca105d880a4439221fe10d42878a416520f0102948028401de0db9024881dec11250b478ff082d1c07e1054b849581c82174704290703c381c39210387869080e1c0e4101778e26871e401260a9105ac810a41c420ce107808700409b2061101f887f8404161e4d0d7481d441f1a0e61011380e4402ee015100c34082e1402020b023f819c403260ba3070841fee14020ee90df2820640ff60e210e008300414d2054b0105819c43ce20b9b07c68053401e20dee85cdc2e6c174e0bb282a5c79340a960207011880fc419c20f0105a7c3be40852041102b8872440b4e072106ff878a2040f07210ff0869643c5107fb839082a44052200930e4887f84350a1e290594824a41e0202a10f80834a416d6054b0423c074407bd06cf810081c8400f21bc905e480f241b920fb9076486b243b0a1d21036783ba437ca08190ef887e8434c2084703fd838843b4202910ff08081c1ba204a1067080a840ba20aa105a741fee14021c0105a88082c0ff60d5e86f7c0dc40801084786b8803941c4202a10e08823940d9702070ff041b3e1a42015303f286ba4080e1df10130821041f0207810530839343eaa06cf0326824040d960d710eea803941c42021101508700438220a110472811fc3fc20dd386dc802820d970a010365838843b420651031080a443fc21a3102da826cc3f420dd306e881284108e0ce10150801840ba20aa101b881fec080106cb85008700416a206cb03fd819c40802095101b88239c3f4106cf8d30839840d9e0b0e86dfc08040e421db906df870441ba2052902508388419c20f010150835c43b420a9101488174416520aa10049872443fc21a850f1487ee437920bc901e4877241b9205c900e487b241f720ec90d648120436020ba905a78007c055601230579837ba169f0a01077486f9410321df10fd0869840ff6040101b8837cc03c507fb8500803c43ce200290330436fe1b7e00cb0148808c407e208e50710833841e0202a10e0082d4414d21a4d02a8810a401ca1c9103fd82d3c039200e283fdc0da413ce1aa103fd82ea409020a8d03af42d3e169e0481007142d3e0402072105a7837ac01c6) (ReplayFast.packedGroup 6 0xb5106ea86d421c170e0b071080a4416960dd1078683384042205d103e68049a1c17088d05a88049e1baa0fd08119c25843fc202910710822341baa02328085c1c84130205b504aa8276402161b30839fc280408021c010710830c41ae2073e86f5c35c401ca0e2101508704414d20d5f847282e9e016e0386837fc22e41a2f04e3068b8275c1a26097b07808388407e20a6901c3c0e1c3fc10dcf8390878a407be0a6904b0822441b9d00978d408025c0601010b8262820ba012f02c902e08025a170f0b8706204373e1c42029105754111e088e09d686cfc103c0e4a0d2a82f3c6a0406020ba901958179c04f61f348195c0cac10e9092384918367c080d032b82bf80fac0bbd027b82298295c0b9e055b0eb080b240b82027a82adc6a0406020453052b8173c070206cf0588807543622055a8367c1f0411560781055487e040bad020b832486b641f021b91026086e0415b20b5a8573c14a407e200b705734178e170200ef03c087e041c821e410598869040bc500ef8d408298415b20f810dc88130435b21c410d8882c421a570a010100814a409420f01015081c0415420d2a84b5c280404021c010600834ae1a56040085d5c34841ae200e5071080a84382208e505d54269e134e1a71005b825ac3ce105e782bf80fac0b26001f02f34268e1e72000082f3c3904348205e683fdc22d4071a0a53006482ea4021f0a5702e78114c0e250763832f81d8c021e1d49061181fea001f00b704b0814a4001e09a28611c02dc12c21c11071082a44184507fb823380f3c0ae21c910ff48311c0ff604ab86bf80d843db107fb8500808041b4e0527030287364371a068f0f6c81fec0b1708f702c5827440fc204110dda81534129a0f010150812ac054a07b5033a86f34351a0bcd0e1c4149e0402000102658111c1c2a1dc10710877e40a4d010f850080804021e0605045a81a3c000e01930ea48311c3db208f703f0827440ff60b4784a681534019204aa80c9c752403261ed904afc7bc412bd00078f4880d843db21ef1047b8257e12c2095e8347c0da40d1e1ef105f8819c411ee025306b84043e021e0afe83fdc126c1b3f0261042083e040f020a610220816440e2505f382f98367a022f06490d6c83e04372204c10dc082b640e2504db83ef8053e0c92014f026d4064e0192068b8d74833ea18df03cd063780912049f0407051f4043e1752010e80a5c2fc402950aef805b814a41e020b290ea48347a021f0147057dc7a4406870343005b4052e3de20a13805b825840abe05bf05098208a11f701a904814288e0c921ad907c086e4409820a22833bc74c43b2a1dcc825dc08040976072083b1c080405f203290e94837c439f20cf9027c823e417520d57029d828040402060506a687b64019207630579c2bcc11690763805b870441c42065101b08312c0376038d03b1837be070203c10230837bc35190d578500808041aae0a050e9287b6401921d4904a380d841896067701c642bce06c20cfa86abc0804079e0000832fc10c40226012b0dc0816441f02078101a0821040cbe0aff06f887b641aae0a5304ca42bfe3a920ae283f5c1fac0401019780cb80f4a014f0ba105374146e040207210fdc83f240f921bc905e4877241b9209c900e4804841d9206c90d64876141b9a051a81e5c7f440795051b84068146c019200a7007087d84178201c1058b83d840ec21d21022982ea40b9e0a5705af87e843a9207e1057f83ba4171e0c36857fc2bfc15e603b78eb080be435d21a610f30877c4076e02ba8053c148c014e04310585823ec3be201530d748052a014f0b0b047d877c402a61ae900538096c15f5051b8e7c80b940a46051b047dc2c2c3a921df1076c8748407970b6103ed4146e0a3603cb0e904148e1dd20b1281e5c0f2c07cf01130dc08164416160f8103c0877c406820841032fc126c06c2065f053740f2e3a9200c905798365e34c209d103a880bc41c071cf102788388411970f010e0880fc41695051b8edc809440fb604c38319820c438220dd102508388419c202a101f48121415220ca1038c82a840ae204c302978146a0fb70a01010081f6c352208f902e68369401f6084f826682d3405b2034d03f08213c11960d5102088380c19c20f01060880fc41b2d0a9f839087a643c5207e702424213e109e0d2106508354408220e21067083c04382204d9030882a7a109f084f0450403ee14020201007d833ce140a1d25055c80ae4139a0cf28427c213c07950cf3867980f9c08ce05710e4887a6415d2048507108148a07cf0d5103788338404220199061480f9a01f702010390803ec030f07a100e68024c030e0a9106148388404221f590378823ec114100fb8100834840e42036b057187ee437920bc90ee48172403921ec907dc83b2435921d850581877c401f60b7f0f66870041542010f03bbc388405420ca10250877040142051103bd403ee1a42048100a9814bc38020aa1071080a84194204a10ee0802840a22077b0ef88043c1ba7052f05128700415420e210150872840c420ca102508374a021f01530081c120416fe1c590766870041c421f1104888044419420f1100818770202a71ae900a940dae15c60201039082f243b0a036b0ee082284021e00fb07108188415220776807dc3484382200a10f90803ec11c1010f86908043c1c420621047087c8415de00a08087c3484382200a10f908238409c2010f0670815c403321e9881b5c328406d6041080fdc3484014201fb0127870421bcf1a81018081094104a0025036687f14369a027503508379a1a4f1a81018081094104a00250da6809d41f8a0e4506b08349a0c2709810d6682b34059a0b650d3a8184c059e1ccd034580102021f0d210548810a41c420f010e088043a17771e2905dd815c21c070721065081bc41c4202110534830a41c050dbb8690836ec0e410b9b869081c8438220a69012c82e6a15270a810e6483fd40dc202410fa08310405a207c70666836a20e4f0d210393819ac1c4200a1065082a4a0c271a81018083d941cea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a501ec82e94074a1b79045687a941e4a0bf10f788070413ee0d930064869440c36032701618088e15660451071b80e8e0b7607690db480e8c392105bb82dd81c8205e706590d2c80bca17770721025b82eea05871a8104d281b8404820a8700d28295c388206410161803cc00820f81046087d04039d02c38ecc8101c35a20b2d06a0838041ca2032d0fa0836a2064f1a810193836c4150e01a50d708295c05861c4102038190404c20223008c40b0e35021ae102298295c0b9e00f305618710400821cd10fc0819041f020d4103c0806c401820ea900588334439520c45031380b0c3dd2052d065840b0e0ac21d808313c2a0406020d2d0ea881e1c02021d2d072980ddc1881032785408269415660d61019383204018600410e6887e04015a062707c0835040f020e01046080304116202c3042f87cb417020f2d0fc883cc43dd2072d016887d04119e1d81062083884365a1b450148816640b6a1a308193c6aa4155204070565815840c4d061b8180871440346061b0ecc81f94080e02610d6882cb41f020d4107008010410e20d31072880cb4064e09a505598358419620da90404836043e820a4b0f1840c9e1b620a8700d286b84132d061b8d408186c12a20b7104c88215417ca032704e1c36c40a860e2904214150e0e4202f1003083da40a8606508193c2a0406021c5104d282acc1ac203270020873443f020f8106a081e0404c20b8904608030411620ab10622831041cd202d104e1836a419620e190fa08360409a21e3103d987ec40a8a1cb0830dc186c0efd01a381a88318414821a3504d28068c00ae0669026541dfe0efe09a5072782ace034a0de902a34393e06020d6106408010439a21f8107c0835040f0208c1006086e040a820b810655804041b021d810fc881c443e810e3785ff8193a0eff0db100ca81e1c3a5a0a8700d2803cc00821cd107c0835040a820141040481fc417ca0e290178869a40efd061b8f7486f9410320d2d029682f943faa061b0339c36c4032a0a4100a0815041a821cd1007982a1c0349061b84d2839ec0c360f810060832c41ac201a503398151a0c370041030d8358419010e7b81a883184346a0e2900d1439ce079603210ea6874840f521cf50e0c870140832058705f887bc401c21f6105e080b943a32089900648295c0b9e0e73073fc6f9410320e7e8739c6a041ce60e83836880244032a0a41073383a0c1cae1d990d548101c04c21ad107c0835040c5a092d073d4395e150203010e28803cc00821cd10fc083e041a82078104ea809841d520541005880894156a0c450655805043c6207f100c282b441cae0a810086838dc1c9e012d0f1643a0e06021c510741803cc00821cd10fc083e041a8207810ec4836240a820c450655805043c62080903f883d54370a0a89071682aca1d071d9902038098435a20f8106a0818b41a621a4907414399e14020951073381cfc11120deb033843a0e38a20cab00a0878c40fe20d7b073fc6e1415670ab30006439ee09a21a2d073380504101207f1047f439ce350203010e28871040c820e730ecc81f94080e02610d68821041f020d4103c0839341a620e510faa839dc11461e30873bc0c043aa205010ec083fc41202000d027282acc37090e73807982b0c00821cd10fc083e041a82078100d8823041d5200b10668872a4188a0e6f0fa080ddc039d07b384c086cc4113e07b281bbc0c04148a0241056d80ddc1c850e6f8540871440dc202470735c78c41c560e53026883104148a02b10e988399e1bd60e6384a883862048f03010ea88091c3b010e53854080c04030a0ad10729838ae06020d8107154397e083205f303e3c23e407a60e47860081c041a520e21078080a8405220529049487524174d05f38d4082a04130205f30f48828b41afe08990571803843ec21d1902a78032435d205cf052b803cc00821cd10fc083e041a820781013082e2411820ea90e32822c40a8200b1066880894156a04210622831941cb61c4107238321e0dc20a9b062082b04190e0b95076a8214c045a1b31044f817e40f8d0e478fa08391a1cb71a81054080c0438a206d10dd88065414820b9500a0832ac0fe21e3100c282b441c9e0e57862086f041ca70d19068a4393e15020981008682914385a0a830706872d21c8f1a81054080c0438820e470725c2e5403220ac10ec0831043aa20a45012080e9c3ea10e4785d08073a1c8703010e28878c43ea20d810ec0438fe18620c2d071dc388404221c11053482044174d01cf82b08073a0be707cf02f9438de13021d55052280e9c19561d31000a810b439690e338540874241d12000d062081a643aaa0a45004580e9c1c5f0d630dc241f3e35020a81007087d8417821d19044c8153c01921ae90031803cc00821f8107c081e0404c2042103e7438ae030a0930811dc1c44105a0195011d4389e0982044107c081e0406820841024d81f4a079701c101e54388e11321ae10e8c41fee3b720763007087d84178202e503fd8248c1c3f08f901e9800b41c370c010380834a41c420f01015080a440a52092905d34385e04c605e6867fc2804365205eb058383414026909238491804ae0226012b02c881e0410820cfe8709c138c12f507d78500869c4134e073703eb83fe40052096a8423c16a4006a087a8559c2acc34b208468559c1c841c061fe1014880fc41c420f010534878a40cb202f10f7c8111a19ff00c902038098a124700c905d48326c12460cfe855fc0d843f99024f853082e041f0207810260809843f02024e813dc6a0404f60300867fc126419fe0bd385e981f8400e90bd385e9827441e690bd38d40827fc0316040702f1433fe19fe0bd3079a4178e14c20b8102f183e040f0204c10fc0839043c820a21055f4160e14020a690594816bc1c420f0107e6835c43e020582867fc1c84028e0bab81b08265434e2075105d581cdc0dfe098b0710829a419fe012684c5c2ec40522098a864dc7a4414360499064d82aca1c1f0361026d40cce060201d50d8880404012e03330dc04049e111a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea705f887bc4096e03a3863b80e8c0ae21c9103c9817a41c420d710148823ac1c310eab857782bfa19ff0cff0753875241d2e09128753c2594186a06650d3283a941dd2036100a78313c14de00a70751c7da416f50e9784b0812dc16a700b701d58003a19ff0bf10f7880eec12c204b70615c3a6c185504b785008348412ca05210490815640a4a0c350332833643af20cee81ddc08041a420d7f06c983ab4074605710e4881e4c07760e21025b835c417620291028282da4346202f1070c80ab437c103a3861482ffc042203a30093c1bc411410cef82188343a1c2700e10fb082f0405ca0e1304b2830d40cca0a650d328248e148600c904cdc1b3c08a60a57013d818dc1dd2099b05c74384e181e0e1302c180324101a098b049183ba43f9a099504868114c14860b8f06774262e350203010fb283d940b1a0b650d3a80d840d9e08c88491c0c041302092300cfc0a14390a090d059a81fd4106e1ae9052b8067a11970a01057487ae40d55058383d280e943d4a09a500d282b9e14860ee90064809ea1c270a7105f887bc414d607a501d282694034a0a430064809ec0d9e0453052b818dc006a0b8e8535c08041c7e0e9b06f98386c14d60495070983a7a16c70a0101188239419c202a10356803941c320b630f3843a7e1d3e0ae701784384e3ad20e1302c18275c1c421a590465429ae040207210000829ac0b0606590d2c80bc43df20c0503348262c1c160ce5071081da408ca1d0503148785438220127010a802dc169600f1067f80fc4355a0f0102088397e1cbe048c8535c1c840b061e29053482ca41c420f010148814a40ea20b4a82c1c08040e42058304b0802dc07be1c1106e8814a41e1a0e21067083c0404220d710556834940e02070d0d868384c00020a6b034286a1405e21ef904c5429ae040207210672830140a0e02f1053582d4a1c270201024a875a412f5058381008160c05e20e13024a82b9c3ad209d7074b825ea15cf02010390878a4153e0a690594833941c420f0105b4835c415ce0e1901568372a1c270201074787be400020c0107108384a1d1f0201039083a3c3c520a6904948388405420d7102428262c1a5207eb000083394395a1e25070c43a3e0e420e8f071081214131607eb0d42833921d1f0201060080004180a0e8e86f9c73c41d2e04f082c1c2804040207210f8a83a7c0b06068507b486b5435320ce5057580a44046203f104728388419c20f010150818a439c20ef902088275c01ca0a2902468141c0bd20e190444872e41b6e1e1082c1c08040e421e29053482ca412520e21078080a841ae21da10573834a400020dcb045c8160c1be605ae8253c6a0406021f65073a82d94072a06e103178129c0da90e9f810081254028a0505054f833921d370a91021483a5e1c420f010e08829a407e20ba68747c2ba419c907d7857580a4411ca0e2101508223416a200e506ea81f5a1d170a7f07454397e3c220893077c81f5419c202310ff041c4e11f203d3060081c041a520e21078080a8405220529049481c4a021f0a01069080f2c0b9705210490833643af201f302e5818840c220e210780810a40f2607e10193429fe1a420721034a86a54152a05d9046c815e436420b210e9c835640cf202950e4a832541a7201c105b087f4414fe019780cb83f821d1708cf00e7831cc0a361d49074581c84021e047b847c80f4c180207010694838841e0202a1065080a440a5209290ff081c4c0382047b045041c4e1e4a1e2105d34043e021e0f2503d4873d438321e2106bf8226415c61f610e8c8032408a605cf052b81c4c1ce70a35073f4399e1cce01408389c1c4c1ce60a71072f4043e0382010f01e58366e03e6062102708184414220e21067083c0404220a690608810a4102207930e4881f841b35010f8500834843ef20f79005c81de43e7207a505d280e9436f208ad0087803ee146a1be5040c8364c17ca1fd5017983a4c10860a870359810540b8603a304504043e021e0e730538803ea021f010f0f7883a3c3d49010f874982694150e01a500648043a1d27073f048743a3e13a207e10fea82f94176e073f046b42ede134a0a8705db806921d17043105a18276c016e1c1106e8814a41c420ce10780873c4195a0701059480f4c079607a90e7a870641a3e1f6105e0812b43a32089900648114c0b9e0a57038983a1e146a07210df282064370a000d0f14869640cb20a590178875a43df2008a8639c0f64100203cb01904146e3d92051a80e7c2804164a02c28467c2804347208ce807dc28041a4200fb0fbc83de40ef21bd905ec81e94174a03a50dbc822b41e4a01c100e781cfc11ae090f83c180e8c121e08a081d1c0e8c0e4108d786d2827440fc208d70fea82f94346a0e39033a8218410d20c7303c1c2ffc0f05073f822880e4c156608a08639c26041cc21d810530812c41f020d410458807643a02090304aa82284366204c502dd4235e078201a680e7c269410861d2d054380694019201ce8243c2294090d0c7783908132c182608a102b8810a417fe0f0102dd80fc4148d0487810081254090e0c77046b831cc12220bff071081e4a039f1ae90d708114c14ae05cf00798010439a21f8107c0835040f0201b10130823041d521c6502a0802c419a21ca9011282ad408420c450fa08393c039e077e8727c6ec41cb60b410516831920eff1a81054080c0406ee1c4106208190415820e53036082e5402020ed5067a87ec410a501cf8d408068c048201cf0e20403ee140202c3007d8233e01f203cb0ea640b0e1402032502f9c0f2c380900fb807d807040f521cf50e0c878840be500fb807d8281e11ee1e210503807ca01f705cd06d281f84064e00fb03d4873d4383205f28193c788403e6062102708184414220e21067083c0404220a690608810a410220d9b0e48424ee03e606210308838841e020a690214810443c52093b0e48439ce1ce6061b8090820043c420ea50fe88070403e61ef10503c1884140e06108739c28041a420721073983de40ef21f390dec82f641392) (ReplayFast.packedGroup 6 0x1d1902d18388c0dc200f305638010439a20f8106a0802c40b4e0c6f04a8817a43a620b8682d3c0eb43d320e19034c8134413e507338500834840e4203cb0179c2d841ef200b90f9c87a943faa02f30f14829a4363209290710833840542065102e8834a40e650eb38fe882fc4083101538f1087f44174509ab8ea482e8c13560ec90d648054c1d6509ab84d582a3c0b4e03a501e5873d2151f0ba501e581ea20b4f05a70759426ae135603cb05d280e94151d09ab83d4873d4151d0ba380908788416860ba300f943ace1d660dff84e480f2c3a410eb3854787a94079604188547c28041a420a8f0dbc822b41e4a0b61075983abc17b71c910071838843942062100888328417b60f2106ff871c417f205ba8547c0f2c1e9a0dbf0195c10c4016e03eb02bf870441c420a910007830fc0ba6032a80a9c29c40b4e0201039086f24179209c900908761402a505a78500834840b4e092b8290824843c420b430e3882e8e0c4206110508838841e02021105348204417461fe082d3c28041a4203010d748169c125603cb05b083de43e721b79055282694346a06e1010f82a3c14560be50430826ac044e1fb10ec88009a151f020102da82a3c0ae21c910411817a41bbe0061014f819421bbf0be506e58218410d20ddf067480b3c03490a8f85ac810a419c20f01026c80a940c220f210547424ae1e4a0f4d06df810c4043d05a785b58169c08620b61010f83d320b4f1fe10500834840e420dbf07bc87ce436f205a7049582a420b4f05710e4887fa40b4e0e210718818c403c50b6b814880fc41c420f010214815c40b4e1c90837bc34840e4206950d4a82a540bb208d902bc86c8416421d3906ac819e4052a1b150ea4827640522023101f8823941c420ce1078080a8438020c0105a8869340aa20429007281e9c0ae21c910f1c86f9410c206f7069c82dac06721ae90113879841cc20766837bc0804003e0db3001180b4c182a06f70e0a43a2e1a4207210745876e419fe06950d4a82a540bb208d902bc86c8416421d3906ac819e4052a1c95064a8248c14be0ee90ea48363c0dae0431006486ba406c200a7061b806ec382a06f304a1c0e040dce03c1021486c541e02086101f8878e40fc209d8852fc0ce41be20bf10f788297c0e0f09d9021880a4407e208e5071083c0405420c0105a8810a401ca0571006481c1c128606e70e0a4250e04021e09013d830543fd20943000041c1e04021be5040c878e402720b57038380002124700e10fb082f04382a0923060a433fe14020cff075f8094c14de051b007c831e41d8600e10fb082f040b5a0923025a4146e1402051b070980c9408f20dfb03fd429be37b20bd907094094e3b5a0e8d070943b0e1402020107618309e147201590266831e4069a0dad061383ba43a920253017c833e4019203610053816b40bc20a6f025a81b4c0e4e00b70ed2837440a560e988537c370414dd0253806486ba406c200a702d681b9c15220253062d4029e0b361e09005382dea184f09ad06f882fc43de20c47074d8309a1d87051b0709811e40ec60dfb851a83ba43db20df105f8837ac1bf50ebf86bc809e41c250cff810081c841f4207a101ec82004009a1c79043c833fc1a1f00b505e082e0a19ff0cff05c1c752401ef1ab9054882d6408520c290710833841e0202110e088304407e206f1005b803da19ff00e10fb08248c0f19099b85218266a1c27051b070980be43a520df10e7c833e409f208f901e98300414f2070106948388419c20f01015087c4412220ca10656814a412520cff007087d841782002d07538303c12ff097f070d433fe19fe0b8306878303c1d77097f02fd4343e14020d2104b281484124205590292806b4186a0665066c875e41d5a0ea5053283ba401920dc10521833ec3d220d0f028f42e0e17060ae784b2830d40cca1a650752829943c120ae685c1c303c1c8f0e4704bfc1e94074a1ea504bf868d4134a0ee90064836ca19ff0cff025b811bc0f4a0ba501d287a9412fe01a50d1a83ba401920dd6825bc69943c120ea6867fc1c840de606a7828f876943c5204bb03534384e14020d210709833fc096e1f7907bc802e43e7207a505d280e9436f20aa5075b82e0c17c71e0900d242e0e0e420451037981a0c07820a9105ac810a418521a350710833841e020211033a8300416a20a69012c81544054a06090378878a41bd20ce90450810c417061ea505f881ccc17c50b83810082a041dd20b8300638126c14c20f8105c4836243e9200a3068487ae414b2065900a287f5400020e61034c831040412016101ab43ade1b8209a4825bc12dc19d70ceb075542bbe15de0ae28675c782434c904b780b38370414ca1d490475c0e4c1d2e0ad385698151a19ff0cff0475812dc0e7f096500b3c752411ad04b78500834840e421d4901c98235c186a0665066c875e41d5a04b704d7c22843b820de902a38299414de0ea50f788147c3c520a690710830c407d20d71024282a440ae21c9104d78236c3d5a1de90e5c429be1dd2036102d48053c1382011305378029c37021f6900b34235e187e0ae28475c1e94174a03a5047587a941dd21d49046b81bcc0782073f0d1a810c40cea0b8302bf8126c018e0a6107c08130419d508d7837382a4416b206af07108338414d20ef900758784211d70bf101c9823ac0a1d0cff85008348419fe0f7903bc81e94174a03a50456806943a9208d7021883a8c090e1ea50759826940b5200ef02adc38d4141600c902ad403be182604cb0475815c2035f0a23058880754362201ff00d780e04073204b1007783504105a05410e54873241daa01408759c193c1d5f08fb0475c2a4416b204290710833841e020c0105a8829a40aa20ef901528182407e20bf68243c3ba4090d0ea3851a87bc43d4a048781b08121a11af0e0f0749828d43de208d70f524121e029e0c4e8707c26940b520e0f0ea48121c10850e0f851a87bc40fc21ea505f28383c1c720ea305374121e18ee048702c18282c01920a4302ad433fe04020d21067f83aac1d5a)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x241044b4350e077e0d42836fc0abc38821d51001f421ee35020a81043d8192404ca07c1036783e041a820781038a877d4015204c10130802c43f0206de8745c6a0415020c25074587ad41d6a0c59022c875d41dca06b50fd281724170a1ab50f72805e4366a096d064b80f2c18310c978edc8325c196a0e910ea481bdc0c160a350f78827440fc2005900b6835d4094e0a4f81b0818940cb605a901a0875041f020d4106c486e04044a011306428293c117e0c550efa8113c0511060b874d837cc1c360b57030580164094e010b81b0818940cb605a901a08750439820f8106a0838043702022504108044c11be09c104b8803840ae1060b871a80324094e06250305835d40216065700a582d3a0caf07210fb08195c016e096106e8814a41e1a0ce1078080844155a0d25059481c341a271b0d074fc232c3c51065783eb805b40cae0e8f833483a3c09c60e9f03928344c3d720b6305a54195e05e21a69032b40b3e35320dce83ebc1d440fad010b82188044c11ee1b810f28816443ec20f8106a081e04056a004107268394438921ef50fa08042c05e21a690167834bc0fca080906804042e04021e4503348055400020e9f0f5c8042a0c171f8d0714837ac05e21a6903058044c0b021b8107c0825a414c21f510ec08358c1cc2016c8305c358c0cae016c86b1c358c04010657832b8398414c2060b07ca41b1e19c202110556834940e1a1b0d046580f7a16af0201077486f941032005906ba805b41bd60d6386b182d5c00010c97833a8325c146a0ee90df28206400b20d7500b6837c417e20deb0253839be1c6a06fe864bc75240dee04a70312816a4192e0e678218802dc12c20dd1029483c3419c20f01010882ab41a4a0b29038686c341cce005901b0822fa1ccf0d1f0fb08087e11960dce864bc20dc01c21f61015a81b84192e01130dc083e0400820996868bc08043df2000103928345a106f0dbf05714129e17820b5306df8244a001f0913074d8003a0def08f9070d80f4a1d170e8b011a870d41d220755034886f54119a1a91037b803843ec20bc100e0879b4094e083684cdc06bc144607de84d3c37ac134d0887818081c44105a07990e5887644110d09a7850081d4434e209a7039b87f8406e2029107108700416a204010014839b2106f083707a681a040cda1f3504cd821d2106f0301041b83c9406421d4d0e9081ea439ea1c050f10822643a3205a3069c81b84049e0453052b8285c023200410e6887e041f020d4103c0806c404c20ea902a0802c4188a0407010f810641d660e67073787ba4130a06c7042f834b4191a08628737c39bc0c1d0e67804881c44032a0e668737c6a041cde1c40810fc6a0415020ee9010f808ec15361c4100618091c18820e5305ef420de0c26030104c0820dc02860a950142869b414da0c79023c80e9435920665043c87524166a07f5037081b3c14ae0d61008c8010439a21f8107c0835040f02026106c48076408420147048683ba40f95014780a3826cc04da0deb037f871b41cc20ef104244051e37ca08190136871b41bd606ff8d3881bfc0e6d014380a18007c1c2e0263043b87ba437ca081900a387a44177e0d6101698010439a21f8107c0835040f0204c10dc081504170206c705c780e6c182a0995079a802d414ca09a503b0825441bd6073685dfc0804382a1fcd063687ed40b5a038d03c68699409320f6100d2837ac0e6e075102d4822e43fc20b11014882c541c420c010fac82efa106f0837059a81fd40d9e0846841bc007c04c608368309c0c04130201810422801141f52040b0fd441b1e350203010e208217c0ac20c8d036381e62094f1a810180826043eca0e7501ca869d416ca1c1906b081b84094e01190020873441f020d410130872a4080e0ca902368184a0def06f704d5825943b5a0e8d03d287b24009a0732841bc00d4028d07338ea481cca135709ab0edc87524106d001f80f48007a02870ee90d748050c14c6091f00898048c00120b91040486e4400460dda848fc247c018e0a61025883e041a8204c100d8803040a820a370436801b4042e071100594085e35021c4102b081d041262021706408191c02f60ac10fd6815ba106f0a010690820dc0a42092102ac81494035a0b7901bc8048410020c350332833643af20ead0586833bc1b66067b0752436ce14e20db300f482064086a0b6b05328294c1b8202df02d48286c0082003507c086e040ea21a71045381c3c0bc21a6485b5c2dac3fc202070d2c829a408b60bba86d9c007c1b660dd70532869940c7e039305ac810a419c20f0104d887564054a08f10e5c82fbc0ce20fad05c58203a106f083701ec8024c15220e210e08802dc1b7d08378500820dc14160b25013c811e4351a0dbf04af819ec3db108378500808043472095900ac80b64069a0dbf0155c1eb4016e1c1107108728406b20485054883fa40ae20e050f4c4282e14160981015586eb4074a1ac90486836fc106e0431074b8051a055702ab011b82e941ad20dbf0774810c41d2e0361034583ea2046f07330d1a87a940cf70ee90d7480d84028701bb00998031c0286067a8155c08040e421bc905e4827241d921b010ef883ba435d202ab0091808dc3ac10a0b810081c8414e20a0b0de4827241d921ac906df810c4016e1c1106e8812841c420ce10150835c43b42065105488174415420d4b0df2820643f420df705d681e9a1a970d4b05e78143c1ec10a0b850581ccc174a03a50d1a8007c1b6609a505b58375c034a063f01c982a4416b204290710833841e020c0105a8829a40aa20ef901528182417ed0a0b840c81ccc14021b79055287f54141607230710830c43972099e8391c300416a207228399c0d0c1b7d03c3854081b8405be004101e1873421357020105408233c039e0c7304d5807a43dd20985077486f941032015306ff83acc0e6604190792873d41e9a1b8506f5805dc12c21f0d005b8157c17661c11029483c340b7e0971071083c04042209990ed081944090a0a91038081f340f56000f061f8021c1132) (ReplayFast.packedGroup 6 0xe2f8d4080644047606e10717408ee04020a810628800d40b520b11011d81dc41882069905228000414760829068a833943bda04c5054f408ee150203010376824041bda0d1907298345402020a3b0ea8814041daa05ec851dc0c0416221cc905688092a1acf1a8103688290405920d6706bb827b403da0a3b0325c050415020301001a878b434820d1903258040410c701d5058882b441a29064b81808754405da1c25031182c441952036d0325428ee15020035076a878b439921a41068c8301c1c5f1f4104fd4301e06020981011680e64180d0d77801a87b521acf0d670549c2a4c10aa06ec8549c205415120a81018087bb41daa0b71036a83104348207b30e448188c0c8a0101054982c421acf0a810180805041ace0537840a82a240a6e0b1100ea8040405da1c250429835dc0c460a4503d9831020a6f0301065580abc15270d8107aa83bb21acf06ed054287d041ac20d668541c6a0438820ed1032086c4419661e6103b542a3e15020a8f01e58106411321b250e0c873d435d203a10dc481e2411e60df3070d803843ec21d19054182a4c111709e904c281ba40f721aed001b82b0c001a1b850e68835040162088b0620839a4011607510f7c87f8405e20291032c814da11170241044542a4e35020201054083e2414ae003705618710400821cd10fc0802b40c820f8106a081e041c020b89046080304116200b10e54810841e5a0a93054dc2e5411a20ac10006831040d320241052282a6c15b60001071783d3215270a810d44833d41c720ed505d086e1418820e6903d98022c3df202f10d3482a4c00770981057687e5404a90cb3850080a4410220e210108870043e0a02be8541c6a040da20a41003f828b4032a1bb107c4831aa1c770da1071d87c12105f082f0ff0431ae1502030104c0871441c8200410e6887e041f020d4103c08098438ca05410058808941a8a04210632831ac02820b9500068082418820a9b052282a0c385a02ed0659401fe13d206e907208003439a20d4102a0831ae0ea21fe10148820441c4202110e0087c1418d50c2f8617823cc046a03a106c3836d437320dbf032bc10c416c204a30d92430be35020301007087d8403820c2f01b2812a417ea0db50d928249437320fb50d748195c0c0f06d10164829040c0e09e90f7481afc14b60037003f80754020200410e68875443f620f8106a08100c0a82028d03228050439da1c6104f94181e0c0e003a832bc6a040b52014b043986c4401571c4107c48295a185f1a81018080e8437120789074d837cc1c360c0f06678113c185e1f6507b2869d416ca1c19046483e240d9d0c2f86178126411320b3504ca86ba401561bb10e148187c198f00410e6887e041f020d4103c087194044a042103e083114198e09b50464833b418c900ab8d4083e240b360ccb0e2082d3e0982089b87c0801040c3d0ccb818086c440c821e41002087e041f0207810ff281f04058a08c9066580d2415a202ae874fc6a04060200630e208190400ce035f07c082b443fca02c50665430be06020c2f0713c1c5435d20aa90d548101c0832090d0fe6822ac04c21ad1052d8295c1f020d41031b80104055206a90713821cc0b8202c9008082b2c15a206410f54813b402310e278d4080c0403aa1b1101578710400661fb101fd80a3402310c2f850086a040e420c2f0e7a810643a320e33071381e8e13d206e9052b8003438820ed103a887f840522081107108084438021aa5047687d6414d21f05020086c340f460149074f4389e35020a8107c4804ee006e0a57056187e04388207810210804ea112f04c1005783e04088600ed044b438ce15020a410dd8806541c660cc907208690413d20e2705a080d041f0202610e328310418ca0daa8719c0c04130200410e6887e041f020d4103c08098438ca0541005880894156a042100a082d04136a07b9071983194190a0e250e1287db439690e33854083a241c660c41044d83d32185f0c2f065781fd40b521a8105a781b44376200ab001fc00fc11920657035f402ae01560d8b84f48362a007f030100c280abc3aa21fb1001f827a414750b4f8406821fc10ea0b4f05b1c23240cae04be85a7c6a04169e0f8102608230401821c650dc0871043e820c650fe0800841eda0b63042fc26d43a821cc106a083804044a0821044a8220a16c70e390fda838a405e21a6904fd42d3e35020301002080d040c920a0f00c28125c13d21e4102eb8008402c20aca8657c6a0404020a810180820340b52087f00a5823240fbe01d50d88820ac388204c102208392414ae0f8103c08380413d2004101a0837d4091e0841077a82d040eda05010632825441c720ba1037a8310412e20e690d208000419920351057a819a43df204748415c0c0414821bb1041580abc3aa20cab001f8150413d20d410e68800da105703010e2881db410560409065780892029706cf032bc27a4029d0c2f848687f340b52087b07c4830ba089f1b6d017a822fe1c420ce10e08829a404620ba68305c7ec4055d0c2f8d40808041502030103678296c14ae003700558232400821cd100ea86c441f020d4100808710413aa02610060822c4388a05410558875443f620a4100a08214c0806095105b68215412e20d99014680db40c8a0c410ee683394113e09f3073482ba43daa0001032687be40b5e1c090eb6872c419620d6d02b68324a0b5f072102d7878a20fef07f70d208190400660c2f04034325e060a07a28057c130414ae0f8104f4802ba08771a810180826d406821d410210873041f020d4103c08380409821b8102a087e0410420037031b827a40fa601d50d888040438820a41065541f4e35020301046487b44059201010e20836040c8203628667c6a0415021eb5062c811641dca1b35002c830640c4a1ae904da80d043a821cc107c0835041c021b81011282084112a0cce86d3c2f0407421b89054b8139c08ce04af06d34228e114603008713c2a043bea00a904f48389c0fa603410ea0810841f020d4103c08098401621f81021d83104112f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49382d481b6c34ca0085024941b6e040207210fb080e4c0db608a10ee0878a4023a08930534873141c420211048881944090a0a91014887874392205710d18828a4097607eb02f482c141b960ae1070e8335a09270721049b8124c12a7043503a8820ba0927064d005583a94125e02010390878a414d21b1907108338439e204850548825ec0c3a0ce5024a81fac05e20a1d03ec424be0e421e290271829a41c420d71014887f8434621e2506e5822e414950c538629868c212170c530ff0402ae350203010d7481ba406c204db00a7823240fee01850d88802a4105608970e2041b6e3ec20de9030b424de3d720ae9049b81b6c3fc10977850083484185e0a1f87bc802e41bb203a10dc481e24143e0da10f8283884042208110ea4825da185f0a010100830bc12b2021d035a876b41af20c79016c87074069a0a8d046780e84371207890edc802ac08971d49071f823cc1be21cf904a481fbc1142044b048581c82089707210db487f8405220e210e088112a015700e10fb082f040b5a04b50055803ae05f20df1027c800b4135a0d730d4080c040b52036100a5821fc0fbe0873060e8061436220ae10415870243882041d052b81ee41b7f00a905b3402ae350203010ea4816a4073e0dcf04d686ba406c2014b03ef821cc030a1b11005540e7e3d720ae90ff080e7c13ad0c2f850080804185e0eb50302828143a4a0e8d013c811e439b21b8d036c80b0c07421b8903c4876e43a920e9b071f837ac14961ed906df873e4129207ef04338251c1b7608b501b0837040b52083b007582e6e3ec2081d01c68359402960b1504394219e3eb20ba70692403ae127e00ea86ddc2f0411420dbb01ef8219c173507ef8690810441e02060901f8806843fc205b903f7436fe11e600e10fb082f04071a08b50d7486a040b52036100a58328c11921b1100ea802ae105600aa8525c37c41c310c2f83e3830bc17e21ef1071a8292c1b7e0db501d086e241d360e1b06bf80e1e1abe0a9e8525c0f2c13a71b250dc480e8415160e1b06f583c04165208a304e9436fe3b720dbf0363c23cc1d360df3071f8386c1ae61f6105e0837ac0d8e0a4a85d3c388419c2029106e886c64174d0a4b854f80804092a0d5f0525829a41c4202910ff087ae41b9d0a4b83908292c070e092f0390818a43c0a1aa5047687d64361a03c302498254c19c90493827d8124c1cbe08ca81e1c2804142e0669051480bc41b6e1cb904d483c24128e1ff903a881f62070f0ca10208838841e0203f104bbc25dc3fc10a4b8500819c4081e1ba9038bc228c08010d5f850082a2c1e020b2906af8228c134e02c7038b4228e38020aa1071080a84052204a105d34357e1ae200e5071080a8438220d5e8545c7c04151509a784848103a142f0a9f033480b3c05e106c7805b825841ba206c70786436fe046a03a10dea8361c06ca04a905fa836fc3cda073286dfc0804150204a706df86e6401c21f6102d481b841f6a0d6103678296c14ae0a17008c8010439a20f8106a080984171200c10458815043952040704d3800741de208a30ff6837ac1496098501c380f0c18820e690000822e41c3204d103d9808b41b321cc881e1c08041502010d034c80f0a11471a810180821a411460b110d888075438820101042a82b3a14970deb052580e1e180207010694838841e0202a10148814a4125203868525c080415020a4b008681a64056203c38522800040786072507314292e04020a81062082f9c1cd204d10000822e41c3109a784d381f5a114703010451804041fda0a4a8617c7524094e0c2f05478359e1b6a005901d082f5c06c20c188547c2a3c3b720d670607c1e2412350d678109838bc1ace08f30607876640e2a1ae90d548101c01c21f610492816343f9a0995013086b44165a0f8106a08380400820e5101968265c003207510ff080a441c421c1106b0835bc02320cb30768800ca132f0997037081fb400661f4107a086d0204271b89048d4359e1c5e08f3007087d841ace0abe8717c0e8412350d67860783a6c1be60e1b048d8359c06c2058d0486838bc13290d738488822fc39c10e2f8717835cc042606e10520809043502024700c883e241a9e0d6b0fa04091e01561a808109c2a04042603978d2081904006a1e2d054f824b40d3203968109c332400821cd10fc0802b41f020d4103c083804098209d501308230401820ea90dc0822c40a821ca903e083cb404260183800c83484006a1ed503a883b443fc20291065983884029201828109c6a0404020a8101808193415060c410734834640ee200010e20816a410c6010101098030e3ada0acf01cc83b54399102138e96819a43e8202128431c218c0601021387c482604042602d384a883b5410aa1cc90ee6800ec38121b310262816ba0427030100a0832ac05da0b11020180db41b510a83834c82a7a1ae70a8104c0869a41e621df5039686fb405e20037002087344015a0f8106a08380413aa02610458802c41e5a0c4101208226c1aaa0d73033bc6cc43ada03310714819da1137080d06f6438be1c5e0a41044d8130415061fe10f5c8360a1c5f0a0102d482a7c0d320e2f000c81d443fc20291040883884042208ed0fac870443e0a1b0d010983e2405a60d61002083e0413e60d6f04cc8068419660f090dac4084e34d21df50178819a43ada0ac70109438be15020e2f0125c69a43bea09f10178831040cd20ac70eb6438be1ac20be7854080c04199200410e6887e041f020d4103c08098417120d890dc0822c413e61ca903e0831040f660d99036a873240c8a1ae50588835ec02010a9f81008000410520ce504eb83c04153e03f105f34359e350209e905f687ba4130a036102c682434132a06cf06b58296c14ae00370020873443f020f8106a081e04036209d5013082e24071200c10ec4836241d521f4904588150403b21ca90f9680fb41ace1c41032086c441c5e0a3b8541824c4346205b5051d80904060205a9052282c4439920e2b0125428ee15020301062081ecc0c4605a90080836041621) (ReplayFast.packedGroup 6 0x28684cdc08d41d2205750d74804cc05be04a7014c4083e3a1a1ef1003b83a440aea04a7031bc0a640dc20dc102d481b5405521ca907c08350409821b8101328044c0c6d062f8f4881bdc0c5d01ef81d086e240f1201ee8317c0d843a1a1ef1003b808d41d220575025380a641b8205a90399818bc3ec21d9903f2807a4041d0d1381e58026214671a81053082e041f020781026087e043c820e410320828ca00ef00770627c10c4371200b704b082d8412ea0dd1029483c3401320ce1078080844155a0d25059481c34189e1e91068f87d841a2607208627c0c0438a21d49068f803843ec20bc10e4c80a64019205a906278266c04ca0d410e54808941a8a0ff5037a812741819007780f78010e12ea00430ea481bdc1afe0e9b071f8386c1ae60deb06f982e9c11ee0299007087d84038202e50e4c80264019205a904cd815d407861d0d077486ba400ee02870dd8829ea07870201054f812540785099b8370818ac0daa01e901548046c133503c383348285c078602f08021c08043d2206f706bf83a6c1c7e0e1b06b9837ac1be608f7014c803843ec201c1017287264013200c90021816a4153e049500d7815d40cd20a17017882e9c078703c303ec8358c0fad03c3839082ba435aa0ce50ff08141c05220e210314823b43eb21b0d01e142e9e3c0a0ba7030e406be0dc2062b036a807a40552011b00d7407be184a1d49037b835fc1d360e1b06f5837cc17ae08f3014c8026401c21f6100f7825de070e004381b08743203df030100f782a8e15160f0105948228c058e067102d4825441c4a0df50112822741f020d4103c08130437020265004e823240c6e0ff500c28182a03df03010e288743435d2062b02d4807bc18a70ce505748314c0b6a06f506fa80894113a0f8106a081e0409821b810132802743e3a0aa3031b407be040205a90315815d4153e0c0502f480bc434d201ef0485c1d440cb2090a80f7c10340dd20a7b0dd8838e402ea1c0900f7816d40dea0df507c483e0400850e8b810081c841d16097707d081e84189a0f1d006687d34356a03d904008013438f2071d043c86c74163a0081063980e84371207890edc808cc01c20bc1005a8752407161e4d03a58072e19f20ce5054883884382201cb009340e2e1be20a8b01c583392046709bb01198793213770df105f8823ca04670a7103a5803de19f21d49047941d2e1c6a1ae903a5834fe13d207b900a68752406c20d3f005a82f0401ed0d3f8d4080c041b620dc10631816a410960b010714834fc35721f6103c681b3c14ae087300c286c4410561c4083a5c1d2c10b703610687837043a92085b0093c3e341a4205a9005581e343ec21ab906148028404221b6100934216e03960d2102d48216c160200a100e88052404661fe10e048204413760e0880e5c339408520f0101f88072a0e971c1106e8814a41e1a04a10710833841e020211015087c441b42091103288728406b20a910148817440e02031d03e682a840e96000b827c8752419c9074b83a582ade06320dd5055b834ec00160c6902d981f2c016a035f043b41f2e14020bc103f4874541fd105b382d98280210ef0dc1016f821dc00c600410fc083e040f02026103e541d2e1a1e0dc103a5836fe1f1a036106df834ec00160c6903fb81e343ec2078a86dfc05341b7e1f610ea486ae21b7f0dbf03c641d2e140201d703a5879843c92014d020083e240122068b01afc7a440395068b8d4080c040d1600630e208019c0e82035f07c08117c030a0ac103b5425de140202010390825dc1f9207c90de482f2407920dc902e48272402421ec9076481b2435921d1d06e6812041bfe03a10dc481e243b720b2f0ef8836dc35d201fb03b082f0406c2074f07b081bcc05ee038301e086c0418d2080b0e088374405ae0e21067080c7c3b420da1065082ec405220d1d00a882284023a022b0d3082c3c0f3f1f8d03cf86f44192d022b83a5875240455080b86908028401a60151020880c7c0f6f0f0103748182434c2014900eb41d3e08a21e0903a7870441ba204a107108338405420da1065082ed40a3a071905508015c11421b01063481edc05af06e903dc869840e961fa083dbc2804063e03f381f9805441d3e0f19004881edc1815074f869083e240e9e0d210f7481ba40f721a610fd081aac11421a5100508054405ae004106b083e043fca0ea9040580b14084501fb86d8807ec1b8207c307b0436de05ca081a83e1c6ba40f8606cb84f4826140dd207b9052d800dc34c21fa10e68835041562074b036580a440462081107108338404220b510e7087c141b6e0ab68365c75240d950db781a5836dc36020abb837082aea0e970a010e08837441c420ce106d0819440ba2074a83e1c0c0406c204db00a7816a40cce031e80fdc0c043ec2081b0d748370403f60361018f83e2407e60185035f812fc09dd01fb837481ee434c21fa103558228401a61b610e08837441c420ce106d0824440ba20ab701a5836dc03f506ab8500832841aa204110710833841e020b5102a8818240e9507cb821081f2a1b7f0dbf03fb42ebe175e0c4684bbc08041a42072104bb81a54352a0a9502ec8236401b205790e9c8356402f20679014a872543fb203a10dc481e240c720291011880fc411ca0e21067083c0405421c01060082d44354a1f5902a88039407a60d1b036b825ae3b7200e10fb082f04382a0c1504b58125410521d4904eb425ae1402008f04b5875240d55096b848e825ac067205a903e1425ae058e09a704b5819c20f871ae901b0821fc01561b15009c819a40f8607bb0268810ea12ef0a010690825dc12ca01ad05bc80de4170a0c35066c875e41d5a088101d086e240f12049300f9c788403821fd100f9818840c220e21078083004085203d303c94124e3b721d49024982994178208eb0487c243c0e4203290e9480f4c0b1e000305fd838840b7602910523423ae1aa608ea8249c36c4092608938194874a41be203d3000183a941c420dc1014887f8411261a650fb08147a112705a9005581d440869))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79d0fdc874d4373a0b9d04ce87a341f4a1e65042680e743b3a0837007087d84178201c10172832643c321f19006482c3c1d220535053183584018e0dc702c942c3e082e0b0f008b8049a161f1c5106288105c063f0431008986e0417220f810dc88010410e20d9d0324816740f221cd5012a86ba40a1a0bf10f788386c1c7e0d7306f582e9c1be60e9b0d40816a411921b1101e1871040a6a07110517420de3a9201b7839982bba0fef096500b280e143cca07f7024941d8e094e073306b142ece37b20e068253c2804094e00f900ce87534176603a103b142ece1d5e0763810782a321d5f0c2504794129e094e0c2501d0816cc11e60493820b8059406f20b8507328124a094f04a700b280de41cca0e8b04404129e094e073304c681b64041e1c048253c16cc094e0eaf025dc263415dd0eaf850080804082e0eaf025d83ad40c0a0a050346811e43db20763003bc28d41bd60a4a8757c1b64178d04a781ba87014094d0c2f8edc81f6a0b3f0df10348826b40b1a1ea50ef8879341b1a02c283edc1f6c04a2059f061783abc124a088106ec81b64151a0481003b430be10ca038503c94167e0742059f05d7c21940e9a018d00e480e14175e0d8c82cfc167c10170121049d4167e14020d21020b8167c1ef200b90dec8019417b21fa504e481e940ed71ba503b541f6e07b2080104e381f6c3c990eaf812883abc02420dfe8757c28041d5e1a39007c81e4a1d5f0417070381e4c12ca016501bc82e141cca0eaf022f40c1e060e1db900e08202c185e086503a6806340392038503e2879e40e65080b8fdc826743d1a0fa50f32821341cf207328617c30bc0d42080b05d9869e4036d0bb385d9825943b5a0e8d03d287b24009a058d02f8820da176701b70e2681a740d1a1ba507dc8399417661d0c8405c0674131a00650ee480594089a0979039942ece0be20bb280dbc34840e420eb30639806dc0e9f05d9046c82c843a720d59019c807ee0ebe09d880dbc233c039e0ba306ff8381c1d150c73838e831ca185f088106ec81b64151a008105ba87f6412ea04810128830ba060f030700db80d9411020dd9063a879d40db20a8d004086c943b6a0b7506da825d4090209e70d5081cbc0982044107c081e04008208410203806a417661f6105e083ed4136e1b9880dbc6a0417520563025c832e40d42055702358753406421f1901ba8748401321c0507a683c94388204c1022083e040f02004104208101c036e0eb30253406de3ec20bc102d187464102e0898820bc0c04130205e504f280604108a00450f4080cd40b2a0d7900f2809e43dca0ba50764830d438f2029507c28105c0e6602c303c981ea403de05bb857782fc435420d6883edc17c40fb50477877482fc41b190c1787808305a018f00c7023b829840b7601b683b5c22b401dd045f83fb81a2c058604928345c0704041e1e2083fbc1fdc0f170bf1075241fde03de08778fe883b643c4102c3850080ca43a520df103fd8059406f21e65066c875e41d4a01ef000bc0da4002d07fb83fd80b0c06bf1e8d02f940b0e058605f3831780f4a0587098d0f6c807bc354202c283fdc13fc1d6a098d0f4681a3404f20479036c87b641dd207fb02f941f2e024a09e300f7416ce12ca0765074687fd41d560df101e9816340c5e03650350807ba024f00850199416ee191a1d9107c0803043e6104bb80f7812ec18321c1902dd412ee1db2074b0007812ea0e97000f00924358e350203010212820940d9a1fc50f4e86d341ac608f303c983e640192000f06c683ba435d21d81053082e0419820f8103c08380404c21f810e6081bcc00bf0361002f41bce1b821e0907e2839140de60de686b1c0da41ac60233863a82ebc16ee0d8d0d5083e621ac7079302354129e183205ba803bc086c0fb5083781b2820dc0ac50bb385e3812ec17661f0d03ed8155c175205bb83d4816ea0fb71db903ed412ee3a1a0e8a85e3c25d4185d05bb804c8124a0b3f1db90f6081f6a09270a01069083a2c185e0cd90ebc83ab4110203a1049d878840f121b89024980da40b3e010f8d5083a920b3f072105d982dbe0ebe1fe10db4878a414d20b6f0494424ee127607208617c30bc106f1db904e781f6a185f08f301d086c94185e083701b48167c13cd0e8b861283abc1d16010f03c98284e0a9e000f8f788161c001e0a1283c9c76e40795010f84b3876e41a16010e849dc342c12750eaf8d4883a2c06d2023f0757820da047f0ba900a943abe16c21f0d05d98153a1c0f0a010690821941ef200b9003282f643f4a0fa503d286e94174a08ad007780e841bb21d4900f780da41c0d00ef8ea4834ac1bb201ef01b4826fc167e1ef10749803bc1d5e0517828b808fc0f250e078390870d4352209bf03af82ea4167e0aeb05d982e7e1e4a1b6905cf872441c0e0a6902dd83884178e04ba85cfc2a4408520e210780830040c220b9e84cdc07041e4a020f85d4807ba1a570c2501d0812cc3ec201c100d283c9403de0d0781b486a840e5e1ea50d84811040ad20d4103c082f0c1d3a084106d0818243e0a0407071083c0404220c010214877543ce204d1010082a0434e207250fea800040d320507062083394348209f1053b412ce0f121b8902594236e07920dc9009081b24090203a1046d81a4a134f0d4901d7870441ba20f0d02508388419c202110150835c4155a0d25038682a84134e1bf90d8680b1c1a0e0d2b0338412ce09660e088691c348c0b0d062f83808204c079d08db8e78813c41c420f010e0880ebc1515033384e083f040b8203328329c1c841c521c09032980bc415c21e29046d81a1419c903ab81c583394075603ae8379c0f040de501ef8540826041d161c4d010687034149a069d034686a74374a0fb9073286b34153a1a79014e80c34393a0c9d0689807bc12ea062f0ea481bdc041e0ee904cd801dc13a207e10206805d4050e04a700d7c38e405320ae302d4810c4016e0a7b02df81c540bc2020b03ef87262050f00e10fb082f0439320299006486ba402660a3307208062c1482) (ReplayFast.packedGroup 6 0xd3901078167e37121fd886e3c08d41d2203a1034886a441b8d07f783fb8167c0742069106e1830bc08be032082cfc167c01c21f6105e08070405ca0493070381dac119e0dff034681e4c3a1908cf82e48233a1bff0dff075a801640f270df103c9437fe1bfe079306f88358a1c0f06b5034e816b41c0e04b483c9c07bc06d207930d4e839943a1a00ef0345c7bc40766097483c9c1e4c170a0ea50532869943de2068a83c9c1e4c039e03b3002c8358a039f01cf02ab803be175200ee80e7c3ed437320db507034124e3f4a1ba502494233e1f720f61070381d821bff08b505e380e321ac71fcd07038265201df0099044c8381c3a31076b8e2686ad40f1a0e07005a4167e0b3e0c2f03b5803bc019a1f4d040080c8401261e4d01078305e08520c170040403be04020721007781d8e1f9207c9009082c4a01df1d49025341dae14020d21020b83de401721bd905ec87e94139203d903b541fde14e207f7075a81ad43f4a05c905c286ad41b8600ef00e081d8c183100ef8161807bc036e03078d5087f44183107f780f780da40fee0235074880e840d221a91018341fde14020d21020b81fdc1ef200b90dec82f64139203d90dd2822b4092600ef0194874a411f20d628249c7d84178202e500d282f1c134907f783fb82de40242080107328124c3ec20bc1017286994178e0a648249c0b0c092607e38fe881f8a0fef0e3503fb86a840d420dff04678073c07960d130d9281e4c37120d2b007087d8417821d190345822621a5702c306534370e0d220dc285e3c114435c20e0786d881a2c11f20e0701ec820040e3a0792822fc083c01010e07870382724024206c903c94381e1a4204170703806b416f20379061c8117c1337078904404381e18e6079307038266c0b47078906ec431ce03de07cb83c487bc40d85079383c487bc403de0793049981f2a0d17068b00f780da418e61db905d486a840e5e03a9026086c2408820f8106a081e0400820e51042087124080e08db02d187934135a0ea505e34168e0402072105f88168c07570fa103d0803343e9a03d9040081c740756008082d1c28040b460d2b0d1c874e41a560a8d07c486e241c7601a10f30826dc082e1f4106b082aac0b661b40846dc27243be20bf1046d42f1e3a920d2a81a3c2fc406710d2b8500834840e420d2b03b9c6a540bb208d906ac87f64067209d90dc480a44102208e507108084405421c010f82803940ee50d2b84f5834ac3d4a09e30dc4838ec3f9201a10f3080d1c18d209b681a3c105c3e821d6d013480d1c00320f8906b083bc4368109eb850082c941bd609ea8695c34ac1bb20bc706f5837cc1ae60e1b071f82e9c1d3606710f388367c19b608a381e1876d207af1f0101eb8228a1b3f0d9f005b434ae14020d2104d383de401720d2a84d3c269c0e2d05a38090830e411020ea50dc482fc419b60c578586824dc09f60e2106d080a443f920c570e048372a18e70c7302d1829fe02420c390f10807043fa2093a82d1c168c184a073b0350812e414fe04c10d84811041d6601cf04678046c1bfe0c2f074583e041a820781070d837ac1d360df302a7801041d3a08410f388101c09a2060f06a7c08041cd21a4100008353c0a0e0a768307c080415020c41034c8183c000105a382d1874e41a721fd90f608346a0b4701cf04678046c1bfe05a301e586c920b471b8905bb81c5c08321ae9038f813043612044107c0835040f0200410728871243a920417071d87f2403421e61066d87d041e9a026901a3800340b460ef104fd426de0e5e04c107c080104136d0c2f80e0830ba0c1f0e69001982aaa1a9f0a81034c819a418820f4d0d208353a14ef02f10672869a414ed011b8792807041c0d068b8194874a41be2068b0f2681fde0ec60c728345c1a2c024206c90ef881d8c1bfd068b86b1834840e4205d9046c874e41ab2008f060083884052201ef05d9c18e4371206c286b1c080403de036906b186a840d4208cf00e78000418020e2106d082f0c0586071380e0800b40e250d6382cf81f5e3d4a09ad0f6c83a941c3d05b38168800ca0ca709650ed683a340f4a1ec90026819e40ca60df10348816340ec605b28329c370c0b66065303b1816320ca71ef100f78349e06d20ba901b280ece3712071686a7c31a4102d0cdb8634826da0ec71aa100f741c5e14020bf10545837ac1c760f010338879c403421fc9059487dc435f2071686f3c6a0406020865021282094004a074d0366806343f8a01c901c286d341bce0c7503b18378c3b721b8903c48357c16560d8d0d7480d841b4e0fc5066d87d841c8a0ce706a742cae0b0e0bc101c34357e04020369069b82a5c1b1a0bc105f88386c1bd61e7106af82cac00010763851a827a403d21ee904c281d8c05ca00e10fb082f041c8a0fc501d9834dc1b1a0d27050bc6e2417e20e1b06b983a6c1be60a8b078080c740f0a0b29050b828a40ca61c75040a81f5c3f3903b386ad809d43712038706c681ba40f721f9d0e3a8350c0765038785f88386c1d36038686adc2a041a66010d06ad4379e184a0de30edc8379c146a0ee90df28206408ee0d8d0e3a87e741ac606ff871a837ac178206fe86f3c2a0408d600c90ec08298417020f8103c0809843f02040703b18175e01c21f6105e0879041c8a0fc50d208175c188107638ea48358a1bc7079307cc4370e35020301011a83a4407421a9106e182194084a0825001281d340d9a018d0fe280724070a1b4d063a809d41bc6076307cc807040fb60ee906f341d8e3b720ba90ec0807a41dd2047703b187d8417820d2686e1c370c3b92012102408083c1bfd0dc386e1801941bb2099b05d94370e1b860b7900b2822040d1607f686e1c6a041502041706e381834033a02810e4082634141a0b75007a8370c022e0ba903998038402320041008d8183a1b8701e906e18045e0796037486e3c07bc018f03690183416ce383201c102d94298e07961f188587c6a0435d2012e8703c6f6413920e06841bc2a04184a083707ce807ba106f0a8104c08105c03de)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d810f308094402be1c1106e88388419c2062105da814743cba061500738317e026a095d0f848238202bf0da70690405ce02ba0b2d070080cb200971a81076881b440096017303fd8105c1a4203010f208320406a2015f062f876043ac204610ea8805bc10c21fa100b58187e1a42088784438228218bf0d210f308369e3cba09a380508031e0e5208a1031a832841c421e1480afc280438220dd102508388419c202a1032883284176a051d055082284080201b707b0804d435c20761002b86c0402be1e610063406de023a1e5c85e7c798414c71e5d0073c70d4023a06348097c6a0401c201c1006d8018c3a42004107c086e040226012e8067c7a44019e00e703fdc70d43cb908878f2e827ee0e5200a0820bc1904082e1e5d07b08037e3c2a011d07108037a082f0de1020b4031e0c2a1e5c820bc19043cba0f610399c047415310dc38f2e870d40c290047846883fc40d821d8100234004e140202010764830d438f200128329c194c3f72099d0f4683e943cca084d073c8370c0e660a8104c08105c0ca61d350f4e87fd40cba0dc3011a83a44074206910d48814d43cea00c7007087d84178201c1064c878643e320d6103708046400821cd10fc083e041a8207810dc0827ec15620b8100898221a1b8706530fdc826743d1a0fa50f4e879943fea084d073c8370c146a09e900f481fec0ca61fb904ce87a341f4a1e650426839e414c61db905e7879d41dd208190df2814341cba093505f8837ac1be60e1b00db838d417820201032981cde3f72099d0f4683e943cca084d073c8345c0e6e02f1045c8268a179f1b8905e78194c0a1a06e903dc83974126a0361032987ee4133a1e8d07d287994109a0e7906d38786418be1f61064c86a843a9203d706b983a6c1c360a8104c08105c0ca61fb90e9a826743d1a0fa50f4e879943fea084d073c819740ea20a9f0ff087be40522023104088388419c20211030f818a4111a1c1102a887c1400821cd1069d83e041a8205350dc082ac415750c5f832987ee41f4a1e650426839e418bd0dc3832983e943cca0e7906e18298c3b720e35032987ee4133a1a5d0f4683e943d3a1e650ffa821341cf2065d06f18231c3cea0ba905a7820da118f06530fdc826743d1a0fa50f32821341cf208c7028686a8419ee0b4f8f48806da19ef06530fdc8267434ba1e8d052e83e943d3a1e650ffa821341cf21b89067b4231e0ca60d238fdc826743d1a0fa50f32821341cf20d2286f1c194c3f72099d0f4683e943cca084d073c803843ec20bc1064c878641bc61e75046381f6e06d21aa103ed81432118f08c703c482f3c0ca6050d0d7480d840b520b4f0d4080c04082e06530d2e829743d3a1ff5032e830ec0dbf08730d88807540dbd0c3b8540826040ca61b9d05ce8697414ba1e9d0ffa8192418760f810060834ba118f0f890463815a4179f01a903298129e3f72099d0f4683e943cca084d073c86e2407ae0ce28463c194c34ba0a5d0f4e87fd40a1a1ae9046382c3e1f0204c101b082c3a1bc7041703298697414ba1e9d0ffa839e40cba0c25006482ea4106e1e9106f1810c4094e050d0d7482f3a094f0653010fc7ee43d1a0fa50f32821341cf200b704b0837441e1a0ce1010882ab41a4a070d0d868087a1bc70417032987ee4133a1e8d07d287a743cca1ff50426839e40cba0de302538044c1a221b8102c883e040f021ef106f9835cc1c7e0ba706f583a6c1c360041043882104183603c381e1814d218370a8104c08105c0ca60a2f83ce82e7434ba0a5d0f4e87fd40cba0a2f060d8164a094f0a8104c08105c0ca61d3505ce8697414ba1e9d0ffa81974094e0bf3829a815fc0dc20a2305f981ec40232064100ff80754085509fb8d4082a04130206530dce82e7434ba0a5d0f4e87fd4098200c10e208158413f504a7832987ee41f4a1e650426839e43de20e1b06f9835cc1c7e0ba706f583a6c0ca602c38fdc826743d1a0fa50f32821341cf203c286f1c194c0de7036102864231e150209810e28831440ca60de78e9a86e74073a1d9d06ce8167439aa025486e1c194c3f72099d0f4683e943d3a1e650ffa821341cf207fa8329c6a0406020653012e82194084a074d0366806343f8a01c901c281f14369a1e79053a8370c1bce02f906f8813e411f203d306c6830040e021c5d071083c0404220da10488819443e0206e5029487874118e06f30d508378a0de70e1f0317831d4019203cf0218818cc1f320117037980dca022f1e91037b4231e1dd207b9005b831d438ea06f7069d800b4118e02748329c6a041502065303068067405021c81047a83174131a00650ee480594089a097905068370c022e036901618245e35420ba9009282dd41be207db82b480eca0587037500e080b0c16ee055303ed4045e0ff601170edc8245a0ff70df1070f81fea122f0917053887bc417e204a7074d80f5c01c21f6105e082174036a0b3b00f7c6e2419c50b3b84c08105c16ea00c9008c8010439a20f8106a083aa411621ca902d481b5412e20d99067286cc413321ccd04e24338e058e0716848bc105c024a1ae9048b810c419c600e10fb082f041992085d00da8010439a21f8107c0835040f020ea90dc0872a40f820113059d80d8403dd0b3b81808105c02ff045d00bf407be060204170107c2324195201d503054245e082e0dc705ba803241dd2001b0020873443f02002307c0835040f020ea90dc0872a417021d61075580c04082e07f7807087d841782085d03fb806d21b8f1b8903c48371c1b820cc90fc081e040f82091705074338e15de1e9106714371e036a0bc1062f41fde0fee010100ea801743d5107f781808170405da0ca88329c194c1a42072103fb81a54352a05d9046c8036436420b210e9c8356402f21a7906e3838d4041e0df1047c80f4c06720c010380838841e021f0100f781b0e06d20c2f036186a841a7201c1012882cea041f020f0e0a82f1c182a0bc1036b807bc06d20c2f0538831cc068f034700fd430be067206c30d5087b041a71020f8fb081b5c0dc6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x417820b82804066e0c690f2e86c04013606c101b181084362204c903c083d843f02011d06648228406a20ca100e182b841c42026901b34026e09a208d10d3080234057d012f8540803240266012f008986e040b22009b07c081e0406820067042081fec0d820dc1020b80cea01b700db076880d6c1502030101d080d4c34c208d1036080d0408421cc107c081e041c0201b1013082e241b121f490dc087e0410420101002981d8417821b89020b824c436220f4901ab8310405d60c81063487974360202e70063c7374018d035385a480d4c0d8204d10dc48018c057f0a01033082d440ba20e210670836840dba02be8031c02343cb900db8d4080c0401b601bb004d875840202048101d081e2400c61c4100488020c0e1200e106e0878240ec20f610dc480bdc04de034b0d3080d3c06821d410210873041f020d4103c08380435ba1d8906c4816240a821f81041083204031206890e84803fc0a920141060480b74151209f107ca4018e09821b0902208018c1f020d4103c0803843c12004101a082b7410820f61036082d0409a2033f054080824188202c1016e8320201b702350634803243cba1b0102408036c39ba0fd900738280435020d21062f8337401420e2106e88128412220ce1015082b843ba2051d055080d4407821da5020081d841532009106e083784388200bf06644039e35020301019780244388204c103c883e043722064905c88040400a602e703b040cbe14020d2101974036e35020301006d80d0439820f81070081304370208210e20804040e12005300738270201b71a81054081b04168204d1006d80c5c0cc21a61010482e841882084103c081104064500db8d4082a0416921ea10d3087e84005f0209006883024005d031786908174409ba0ce107808374411ba09fb031a40a4e35020a8101808798405260317006d808d418d200c903ae87974360203890584803741f020d410dc880d040c921b090d68879443eba06c105a087104020207090e3080bfc13820c410f0480c3a062f0431018b8035c090203a103c480b2a062f1a81006481d7407120b0907c08350406821b0905a080c8a05271a810180806441eda06c101a0873041f020e010dc082084020200db011a831a401921e5d0d808120405fe04310f68823240f1200e1014940bfe00a60fc10073c1d8401c21e0901e083d8401ce011d0f0a80bfc143100db806b81204074207890dc480b2e350203010165877c401b600410fc083e040f0204c1013080e240b12042103e080c5c01c20bc103b080c2c1b021e89018982c443d2202c90e2080aec1eba1a608185c0d8406161a80818bc0c04062e0d81006fc1d7405270a01069083b443cba00c700508704409420e21015083684154202be806dc036c05261e0907b08797401be00e68139c38841e021c1102088221a01af01bf013b820240226002305c88036c37220791006b81fec04e6000905e780a3a04ef07fb013b81f843f4202a7023080a8c1f020041006d8069a026f02f103308058e02c61cf0813bc09dc08c201370ef880a0c01b601d3014b82f3e1a4204170f2e87904018e1e09005083d84179e0dd0804fc33840a3901d385008348402a21ff100508797434c20dd1067082ed40a3a05d100e94069e0602086103e886c04034e03c103b08027c051501378690837c417e202f10e78813c41c420f010f0a8704407e21fe10050800440c6a1e5c80dfc1fec037e1e5c80e9c039c0c2a06610572804d2037f0c5f071082444016e0dd1067082ed40a3a05d10073818541ec20de10f04879040082002307c081184370201be812fc710418c207b0862fc34843c2a1c11005086d7416ba06348025c34843a4201c10025877c41be207fb0f2e8317c106200a10e088388439e2025e862fc097c038f0d210e7886bc41c4202110e0881bc413f608a08025c29c400961e9100e38798416c20c5e80efc348403be00a1028e833841ba101df86908031c01ce01de862fc1fec3cba00c70690802841ba20c5f05e7c33840a3a0bce80efc028418bf0a010e08837441c420ce1031082ed40a3a0c5e8399c1e0406b901c785b081fec3cba01c7004881ccc360201df071087c4412220ca100e98228400ae01370ec0804740ec20b8107b081e0435c201f78fc08390203bf0a0106908700438220401005087574018d07338540831840e221d810530812c417020f8106a081e0404c208c1055887e0402ba0fb1064081ec435620de101588770418820ca10d20838841ec21e1503994071e140201c702308077c36020391043087e8403ee00cf00ed829443a2a01b30101838840ca2015680d9c3484018e072900e28228438e2041107808184203bf0a010d4083484060201a701e08070c15c201df076886f44388201b3078881e443e221b91071082e4403d501df85008033c03bd01c380e183482038f0a010d40834843b020a61025882e041f020d4103c0813040362026105c482304370208b1055887e043d621c4100ae83b44082e00cf06408790406a201c70d808076c14120ae100e1c244439c20e210670870441aa200a1045081684018d01c7854080c0413021c510628836440dc20c41002882b041262013106ae8040439121a45079886cc40aba0e8080e9c11840e221b0100e94012e1a42004b0218820c401421c1106e88388419c2091105da814740ba201c70f308070c1da20bcf009a8370a038701c3004d80e0408c21e5d00dfc280406021c350073818540c6a01350ed282b943ba21b0101c88218402021fa10ff8806fc34c1004b85008012c01461b010748806ac03861d810f3087f4402be1c1106e88388419c20621065082ed40a3a08a10f2e8047418bf0c5f030a406ae35020d21018081184034e03c103b0806ac02b61e61004f8040407a21c41003186b841ec20da706e8833840a3a0a62804fc28041a42015100508797438220dd10710833843e22091105da8147415c20615007383c4437a201348051c6a041a420301005181fec013e016f00c7405ae16a20e210328405be1402) (ReplayFast.packedGroup 6 0x2f701c1832841aa204110710833841e021c1102a8875640c12061101f881d5c0ea60361039541d4e3a420753024081a84098d072b839583484056e1db900f3c079c052502b78e9087f443fc202b702408131e0192004a8375c02dc38220e210650806dc1431069f810081c840d3e0fa1037581b9c1852021103788170e1432011d035e40f6e0982044107c081e0406820841017d8126a087f0b41026980d020bff04b106a0807620bbf030101cc875441f6105d382e98177c0bfe1d49021f8724419d203db02e1813ec016e0e2100888131c023d043f826382a4418520e21010881bc4357a1c35021f82282098f011d0d5e40ffe3cca0e650d32803cc14c902778540826043c120e4103f281ec4173a015c80dfc08040e420fc90de482f243b0a01bf013b412fe1a4203d3038083c040a5200a08289c1c840c521e150534808543c521b29031a410ce0f520dc102194142e157a0a58821fc278403c21c110f70810fc1a4104cf874481b02087f05b1015e8028208670433021f80d44099e0a3504f4807a43dd2050b06b4837c40a260a410205812fc07fe1e410fd48378413ba011d02d48131c119209c1058a810c41142033706504142e35020ee9037481ee409520edd0f6e86e240a0605a901b08123c1f0204c1028586a043882082d0340827741c52041500e380bc2099f04cf06b4813fc06c2048b0d4082a0435d20a410120804fc09ee1df5006483774095209dd0277810c409e504ef81b3832841aa2041103788388419c20f0101088223416a21ce1030486bc409de0f8101a082d040d8204d1015f870241c521ea1070482b84397a02f0815fc3754057e002f020a8023416920660815fc3b4411a20edd020a80234169202be8277c13ac09dd043f821f8104c0b520ca90154872a41f020d4102608098439a21d4101328127c1ad20407072082804019204a90dc48042412120401003387002082709e900f48390439a20d410e548104a087f04130154872a41f020d41013087344080e0e4106348032413ba0681025486e2406ce0ca1071081e24087d043381b486a04040207210d5082ea407521da906b4812a438820df102b4813041f020969043880aa4086606810209800cc1cd2006301d7870440a520e210780873c40e020b290000819a405e2040f04ee4018e00ce043e821bc2a4418520e2101088704414d206f1021b4109e35020a81007087d84178201c10fd483ea40f52042702038018c0d0206e106348102c07521da901ff87104110a04c10d2083e041882087101bf4018e35021d2d003180da435420ba901d4876a41ad204a90e20837c40ad204c10d8483e041a8202a9035480d6c117a03f701d7809a438220529071083c041222070102158104a06b70a8101ad809a43f9206090780810a400261a410f3483104148a0cbc8009c27143d520999025e83fd40352097106724018e1a42040b04f48032413ba04a90031823e407a60c010380838841e020da1029480ebc0026026901a98382200c71a81010082a0400c603ff03c480cec00a6009101348710409821b0907c083504068202a9035480d5c199209c50019839a41a32041b004140cee350202010540812b4117a03f701d7802f43e7a00910134870441ba20529079e871041c420ce1078081cf4098209110e78814740e020b450d9e83e04068a0b3d04b480cf43a7a0d3d029e824f4027a1e3d071e818f4347a0a3d011e870f4187a043d041e800f408560cc906f08690406760c410fee81a641fba000103ee8177437ba02f1054c82f7407b9042b810080d4400661ddd0734819a40001006385408190436221ea9075483e040082034103248332404820c41073481e2400c6043102154018e040200630134827ec01070d69008487f241b421f0507108084418021dd5000086ea40352067084fdc2b04083504278d408098435a2084107c0835040f0202a903548110407f604268009c28041a4203290e94833e411f203d300098300414f2070107ec8388419c20f0106d0814740a5201a10f84827ec39190053850082a040e42078900298018c07fe008306f08377434820c41034c80bac080200130e0081b743e0205dd0710833841e021cf1065081474165202f10f1486ca4091a0a15054c40bae0e420fd90484835a405d60e0906d08388418021e1505348107a05d71a810230870243dba00d1017583e0409821c410164832a402820733004e40bae0682036105a04020e35020a8106648290400661c4107348130436120f8106a080d040d5209c5068c8020c121202ea8041c28040e4204010009870043e020669071083c0439e20b2901734018e14020201054081c841da206410d88810043d521c010f8083aa41c420f0107c0873c40e020b2900208332404820c410734800040cd202e781788103e35321e288029c2804350207210029810041da20fd901ff806841b421f0507108084418021e15053487754081e1c41052083324083f033b020f4103e150204c10d8483e041a820341015481aa406ae09c50664800cc1a32040f0175c35a40835035786ee8104a00a70053069040d6e06d21aa105d4835a409520df102b48277414020d2101ad8100400a71c0105508388405420da102508068406a71cdd005040d6e1fb201a10f82808443baa040e81fbc280407ee040b01b486a8417520d690254837c40ad203af0e08812841c4202a106b882a840802040e819dc080415020de10d2087234188205dd034c8000207ef00c901fb4019e1c4209dd065080d9e114203e280e1c388439e1033787108278403c21ee102d840c5e18ca0e248159c31a4019201dc81bfc0ac408d100db8710878543919002f8d4082a043dba002f076e40a4e0402072107e481f2437920bc901e4877241b9205c904e48072402421ec9076481b2435921d850e8e80a4c01b604310097812040742041703c480dbe3502030101b786a0409a2037f05a086ec43882044103c08210405661a610f2e80234062e0660820bc3b440f1204170fb083d840c821b1101b18026c3cb9))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e2859bc6a6405e1083382d4820ca154f081703708690402ba0acb01bf80ac4154e03990034420ce3502030100f48206401e600410fc083e040f0204c101c481f0416221b1100ea87104020203d103fdc0ef40f310b27810081c8400f20fc903e486f24179203c90ee483724139201210364876143a3a1fa103f082c9c0ff60b610dc48748409020ba9022b41fee0ff608330597877c4166e1ae901718748435421e5d06908031c01421c110710832841142011d059983d8210670481022b820ca164f0301021882c9c0cfe1e6106c081fec163e0b0b0ef880b2c09021e5d04d18044c3702059105c883e040f021b9101a0821040f22049b057b4268e134602f9058d40b2e38a20c250d7480b2c09aa0d3107c080e2401bd067f8690819fc1e621d9906aa827c43cba1c35058f82c2c3be202fb0e9087f441636081b00638028403be04a107ec80a84020e0aa1033142c6e16360480817dc76e405f60481008986e040b220b9107c081e0437220341042081e4415ed02fb840d829c405f61d4901ed40bee05f60f810d6e809843b120d8904c482a2401360e2d0468809bc3f02078101bd4026e06020f55014983424091102fb81808010406820af7017d86b4410820d4103c082b74349209f50faa82a2404de0ed1004d838b41eaa04888137c6a043882026f0640839043c1202dc81edc2a04130204c102208392407b60f8103c08380410e20df50420871243dea0ef506208057436620c6502b9828ac0b6a036105d086d143b790573823087024154e1b00833fc0c0438a2067f024080e840ae6030103d7876e404e60693054b873c41c421c010163877c435d206fb01b083d54082e036e8139c0c0405f20df10e7c877c40df60f55013987a4405250273869081e543fc20291013980fc20cff0c25033f81fec11fe0b2303fd823fc04d60b1b8e908012c1635045784ff8115c3a4201c10469879841fe21e5d0e1a82c4c0936004b0e7c8253c13461fa084a7c6a041502094f00c58298409620f8106a081304016201d90e208317c1c420a910fe882d84160605710ef8825c406360c0905ca80e9c041202ef06de8310211a71d610530812c419820f8106a08380409820d890458802c403b21cc102038012c11a50457822b877c41be2040700fb81fec16050457824d8115c03ef1f6105e080b941ec2076102e7822ce037e1d60822bc1fec08ae04c107c0829843ac2018b04594115e08ae0cc107008730415ed04578eb08115c11671fa10459873e4037f1e6100df4268e18be0e210e7881f840d250c5f86908704418be09a28459c34840fc206930e7886bc41c4202110e0881bc4016e0886813bc0804395a0038845bc38041de900bb805d803b20f1f1a81018081e3c362201d5045b82aa4080e08ab013082104165a0f8103c08380400820871022080cb438820c610e1482704091e1f850ea8809da116f1a81054087144116e0ac70620836441c8200410e6883e041a8204c102a08710438520b710459805040a92040883c7c6a0406021c5103c782aa4080e08ab013086b4410820b2d046483f041f020d4103c08380406921c29069881aa4088205bd0204871041f0a0ad1032080b143d51078f845b81e3c119207c1045581e041b2201f683c7c6a04150203010e2880d2438520ac30620836441c8200410fc083e040f0204c10ff283aa40f821c4107e08190408120ad10f5483e14058908b78540834c4188a0f8103c0809843f020c4106c8839020867059502194165e14e20597045b41e6e1a420721034a86a54152a05d9046c815e436420b2104bc8356402f21e79073c819e434f202950e4a832540f3602578fec8095c14cf1ef10533803240f1e0d3900d482ea4071e01e902038098410820f8103c0829840882059100898289c02c5038f8100868c4071e0291011880fc40bc20e21067083c04382a090502a8813c4085204110f04815c4114205e9060287fa41e3209f9017883054082a1e39052d8290c02720815009b4058e3ac20a030d8a81af43cc201390334869c41ff2041500b1404de006e057f002087e040d7a1b1507c081e040cd204c105c08280c3ac201390f30869c4082a013680b1c058c05e1043386f280c040bca09e500f287b94086505f7832486b641f021b91026086e0415b20a0284b9c38041379050b869086d740a150433821983ea212b70a0101008348412b6096104b98255e0e420957039082a441c421f5902fb8260c124e01bc81d3c2a04172a020901d383e0409820261022b83104096202290301874c2074f0a81007682984074e002b022b415fe07d6057f0203800da0a2704010000828043d7a1ca504ae83292100f06e10d748201a081f072105348103c0a2505c780ae81ec20907078903f0836d41aea0ed904308196c09060d00845bc6a0406020425001287f140392038507e281f14378a03c50d74822dc1a42072102e380a6c08a20827045d83e6407c6004e845dc76e41176035101008348418d21aa10f0483644115e08c30ee0832841aa20e210670830040c521e1504f0870443ab2021501a2879643fd20001034d8028211870d210461829a436320b290e628388419c20f01010883684394203590650814740a521e1d0662822840142021501a2816840252053f034dc2a041cd20c41013083e0400821e4106f083af40e5205dd054c40f8e114203e3075e410ce0602098100c082114008a1e810fc283e14086505d381a0810841f020781013087e0419020de102e940fbe350203010020873441f020d4102608230437020ab10e20805740202082d02a480e6407dd071b834f80be406521d2906f8873e419f204f9047c81c6c3b820ca10710830040d360a0103b7868e401f20d7903ad41dbe0ede0a0102b3815de0aee0ec903ad41c6e0e3609c9009081b240dd5071b8500834840e360a01034b8170c1af21d3903ad4170e0aee0d590047830041c420ca102e1415de0aee075b83ad82804040207210351801e43f721bc905e480f243b920dc902e4807243d920fb90ef881bac3b82) (ReplayFast.packedGroup 6 0xafe824dc6a0406020715024d8098435a209ff01f583e041a820a610584875841eda1e8901de4307e183e0512857dc2ea40d6e0afa8579c26540fbe1fcc86abc080405f203290e94837c439f20cf9027c823e417520d570579814ea097f0721025f878a419d2050a8579c28040402060506a687b6401920af3005b870441c42065101b08312c0376038d02bb837ba09870201039087ee41f9207c90de482f243b920dc904e48072402420ec9036486b243b0a1d1d06e68130a07cf1fd101f34130e098600c90291803843ec20bc100e082c5c1ec207610e908114c175205cf052b82d7c3f421d4903f0820cc03ee045701db4148e0a4601bf021882c2c1b2e1df104e586ba4025d01bf85858365c3be209cb0d74806fc04b608b28261c73e405ca052302618365e16161d490ef883b643a4203e785b0811fa098704c30e9080f9c3a9200c9022b8365a09871db901288130c08ff0a010100811fc352208f902e683694109e0cf385008080419e6020103908061c04020d21039080dac15c61fb90de482f243b9205c900e487b241f720ec90d64876143a3a0b030ef8814bc16fe1ecd0e0082a84020607768297c3484090209cb02978700415420e2101508328409421dc10050814440ef61df106e98040e020609cb8d748272a11df0ba102214152e01921e7c83a3c2ba414b1047f81008032c08fe07470ff08152c11de0a010100834840e4202f90194874a41be21cf9067c813e41296020103908140c3f721bc905e4877240b9201c90f6483ee41d921ac90ef88099c139700c904e541d1e04020721014880fc41c420f010e08829a408520411045081d1c0c3e03c684e5c309413960ee900254032e386a06910d4881c8401961c110294838841e020a91014882ca401261c910ff086a143cba1e288065c39f40196029101f8838841e0204290f2e8038a11670c2504e583ba40192004b0097c0d84025e01bb045941fce06a20af4834fc1a7c14e20cdf03f98327c14020201075a806343d1a0e8d0346809e408f21b8d05c68701435d20da30d46819ac1b5d0da3802b832841c420a6904adc752412b5069f82c38144a0cd70d2101c6819ac0d3e0da2866fc2a04131a1d8d06538337a0a270419009287b6400b20d8d02c68329c120d0457810081c8437920bc906e48115a018f0d210f2e8031c014104df8d4082d0409be03410e6080b241f020e0102608208438821b1107e04115e3b0a1d1d022b8120209c70a01010081c8405e206690271878a43d721fe101488388438020c01035287d640a2509738e80825cc0cf9056b85b386e620f7f1e29069082ba436520a590d3e8028206ff09810158809541aaa015d0d98808b406fd000384b4821c4154d04d38d888134a10af1f61060f8354a12070a8101308362412060c408337c6ca4353202f1052c819bc39e105338f8682dca0af70d3900e081e6a00e71a8105408291418821a410664827cc14820a7d0e2087f0408f906bf835f801ca13df030104c08179413ca01810422801143d020d7900f287b94174a0ec90fc28109c13dd096384b183a940af60533042b80be406521d290e7c81a4407a60003053c8388419c21f1101ac82fa406c207bf067d8699414ca071b02b54215e37121ae9040680d8410ae0d0304b88255c132508578e1a82ef200f7041503594319e35020a8101208290418821c4104f883084391109078540876e4120e0c670186801ec3a19090785408343400f6050c8633c307c121a0d69064f826541b820c67052181ada183f0c9f060f4337e00f60cdf06d88307a1207020907ca4307e3a920c1f04818119c12b609068267c1114099e08c8803dc6a041502007b0d4082a0410ae0a8104c0832fc111d00738d40801cc09ae0fc0865fc2034197e1d49048180d9c35790cbf8d4082a0406020cbf0fb283d941cea1ff5013e81aec35d208c90324809940f82082107c0835040f020e01013083aa438fa1f810e608310419760a81036082d0400b602090de08346401920c69063e8332408fa03650dde821f434ea0b4901b3810541b6205e102f7432fe35d20cbf02d5836c408660cbb065b8260414e60cd30ea48240c06ce007c82d5c327c3a92090301b381ef2099f0a810324820841f020e01013087304099e0c40813fc1904199103eb81308210407d60f8103c0825a414c2064902208164407021d6100c4809fc06921c290fa84307e35020a81060f816ac190608030d4080c0415ae1a8101808322c18fe081f032183ba401921ae9034386a04155e0fa9003a838e410d2086105a0823dc13a203410ea083cd41f020d4100238130411820ab100ae8097a0c870643063d876d4373209df064786ba418d206e104c78174c10d50adf856f8228200df1a810180801bc18660c430631825943eca0f650ed683a340f4a1ec90026819e406ca0b6500c480e841b82064903e083e040f0202610fc08101c1c8202410455869d43ec21bbd021b804740dce03d302c781c04102506b786128032400de06b7050dc6a0415020c33050d87ad418b20ee50fde818940b520a0f03248099410421ad907c0835041c021b9101c486e04044a0ab50e6082b6411be0c8506cc816d40ff6065b05f88300a0ff70301040c86f94396a0cd50e1281fea1807030101c0875840cb61c250f3087bc402021ff107de805b40ea204150d388300c03360e6c850dc6a04143604b5060a82994134a0b6503b0822d4016a07430fb0817ec386a07bc82fdc17ec07a61d49061f804740f790c3f861f8185a14370dc1050d8283c094609650ed683a340f4a1ec90026819e4072a064903e083a441f020781013087e04080e1e4104b78690434ea1bbd0fb0804740bc21d490239816fc0dce00b702c74103e1a420a91071087044081e0b5d0050410ce130203350219427be08660980845bc22dc18c90beb850087de436f20aa505f5827bc0e421e290f78838d416c20f250e5c81bbc365201bc84f7c1c843c5201bd04f742dce3de20b73041f81d7c172e0b93021782f2c086208a10e1a806f4177a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x201069080eec1d560ead075382fc43de2027b01d140eee07760ea70ea48244c1857027b05a940eee17e21ef101dd830ac04f70a010690825940a42092102ac81494186a0665066c875e4086209628535c03843ec20bc10172829ac12ca0c3503328299408f61a648419c20cc04f50a6b84f7829ac0b0600c904c5804ac1dd21fcd04ca8243408a6024f0521820ca0257030104c0804ac033d0a6b85f887bc414d607a501d282694034a047b85218032404f6019781278114c10650b43812b82d0a0b970a01069080f9c0b950257869081c840d2a1a95054a8176411b205790d9082c843a720d59033c80a54392a0c95069c8070416c21fd1012b8065a16870cf300798393c09861d4905a181c8408f600fb079281ea439ea1c190f10835fc11320ae3007087d843a3200c902298173c14ae0e730390828fc0c360a0302bf8003439e20e0307108696408c5061b830d829c41cb50a3f8f78827440fc20e5b0006828fc370900fb80e0803ec07ce0d9a807dc28041a421f7907bc802e40ef21f3903d282e94074a1b790456803ec176e061b05388281a176f0bb7010083a4c10860a87063b8261c0cd20ae10582815c417fe01bc85dbc27440fc21fd505f281e0c176d0b43821882d0c13b600b70e08837440a520e21067083c0439e20cad038082ca407a603e703d4873d438320d1f007087d84178204ad0e8c822640192045302e78295c1d0e057f82bf8280c16b61abd07a68003400f61b848727c0f64100203e701904130e3d9204c28079c2804164a03268679c280434720cf28503c28041a420a070fbc83de40ef21bd905ec81e94174a03a50dbc83c94038200f303c1c06f40f0500f384d28210c3a5a0a8700d28032435d21ae102298295c0b9e00f30020873443f020f8106a081e04036202610754871940a8200b10668872a4044a0ab50210831141c9e077f010082a0406a202410620839a4037a0bfb0000819a4130e0ae08503c2804064e0a070679c03e407ce1d4c8193c2804064a07cf81f387012140f0a0700e081ea439ea1c190f1081f3a140f0a0702e6836940fc20327067981ea439ea1c1903e74186e0c360a01069081c840b0e0f79005c81de43e721bd905ec827240f4a03d905d280e9436f208ad0f5283c9417e21ef100e0827dc1b2600c90d288068c04461a8104d28210c150e01a50d708114c14ae05cf0e20819040d6600f305618010439a21f8107c0835040f0201b10754802c419a21ca906228189c057601bd0df282064138506b3818081f9403d20407013086b4410820f8106a081e041c9a0d31035487d54037a06b30ea880404030a0d1504cc82ffc392106b38180871443b020d8107f8878c43faa090102808105409ca06b305f240aee3b020ff10fea806f4082a02ba80d1c6a040da201a303398766403d20407013083e040c5a0e3706d8806540f0e01bd02a180504101207f1047f8270e17ca007b0fea4150e12a2085505f2838a40a85067383398254410aa0be5071b8270a0ce70673072b838de134a01bd071b4395e06020db100ca81e1c150e01a500798114c35c200410e688395c1f020d410ec4836240a820cab00a080404101207f107aa82f9415120e2d071487f5405e2041500de419ce130a1be5040c834b417ca1fd50339826941cf60e7f07c0823040b6e0c8100de8057439a2041506a081acc156207b10d1a416de0b6e0720873fc1c8400820c8102dbc3784037a04150d94818543c5205b7028e4161e07ce03210ea6874840f521cf50e0c870140832058705f887bc401c21f6105e080b943a32089900648295c0b9e0e7f0d4083a0c350203010e28871040c820e6b03f28101c04c21ad1042083e041a8207810020839341bea077d0698814c40d521f550dbe804640dc20f4d073b878c4030a0ad10715834543d5204d10d5e813b414fa031704a88355c1c310317818b82df406fa0e24818bc31443afa03168735c2a0406021c51007982b0c00821cd10fc083e041a82078100d8823041d5200b1066882ac439520c45073580ddc18820e530d5e878c43aa21d8107f880034082a07be8735c2a0438a206e10735805740bbd0c878180814043da20c84872dc10640f8e07cf8d4082a04130207cf0f48828b41afe08990571803843ec21d1902a78032435d205cf052b803cc00821cd10fc083e041a820781013082e241d521c6504588150401620cd1011282ad408420c4506328396c38820c8707a686a04150203010e208392c06020e390dc281f84357a0e430ea8876041fe2000d020a81d441c0606b283e7c1f3c183d03e780e080f9a14a71db9032f803843ec20bc101728294c1c3e012b809580324175205e7064d82f4c04f60d7d05d58093c3ac21e6103a3838a40cde0c6d02fb87fc41fe2009704e082bec157d066f8390810540d661cf10710829a43c52057d033741d1e040207210fda828fc18da04150705869643c520a690d8c82ca412520e21067083c0405421cf102e881b941a5202f106ea819a40cc2000105b4825ea0f7f07bf03a881d1c16950bab83f087ed4147e09d1063642f4e09320bd30d4082eac1e6a09ff020381ef40d6e007500c58178a0d6f0e29035b80d84132a0afb857d8373a17570721035b82eaa0e8f09610ff042d2e082a07bf05a587f841ba204ad067080f7c195a074683dfc1c8405220e210e08829a404b207be857dc7ae40cdf0ae903374111e1502097d0f164355e1ae208f106ab838841e02066902234355e0e420d710478838841e020a69027880b9a147f09ff00c58101c14c20b8107c081e0409821f81051f405ae0fc209d106ca4294e140202010302828141a9a08b501c68294c01920ba9052b8173c0afe045301c08758414060b5b0d46811843cc2054d00be825341c52041507a88018402d60660832fc197c1aae0afb0ea48308c08ce03cf02b8872443fd20c470255828040402069f02938181439b21b8d034787b640936058a857dc280404020afb0302822d40d1e000700c987524188e1ed9047b81f8413a2049b05a342bee15f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e29027d82ca4398a0e210780808441b420911032880a443e0206e50f0e834ec1b961a308311c188c195e07f502d486a0416c606d10dd8800fc00df006f06c542d8e101a087f043a82d8c35020a0f07c08130438ca1b810e20831943f820021042f825441c720ba10fda870241c5202f10d34813ac1afa04c506a1816ba141f030101a081924141e0185024b81ba418da0d4306be4188e121a1fcd0d4082a040b520623043d8100c3bea00a90634873f43ada0d43000c80fec00e60951057983e040982026105c48719411621c41063286c440c820873013281f041a820781067e808943f020cc90120813f41882077103d98366412aa06f48579c6a0404020a810180801040c920df505798232403aa1b110247871040a020441072481e041c020841077a831940dea0971052283394188208290d20800041992066903f9401ce3502007307c0819241bea0af30464807543622048f0e208321c116e0e488039c6a040982026107548719438820c650d88821cc04ca07c106a081e04044a1f810712801cc12e20999067240fee3502030103688290407f60f8101c4876241b121c650dc08220c18ca060b05448215412e6010100ea821cc04ca0d4102a080894028208fd0642425ce01fa0c5504b9805020c17030107ca80a243efa075c81fdc0c040082064901548332415e608c901468075407f6060a8441c080413aa1c650dc0878b418ca0e690d2080004199206690e6887e0405e20d4103c086a64044a07c106228220c13e70951042a87734113f1c0902d74100e35020201054080c040d9e0a5b052b800dc00de08c900208734403aa1b1107c08350402021c4104ea809840a821d510fd8829040282085302018254416da085504b883664051a064506208773419ca089f04f9839a415d21ed50000819343df205af0e0480fbc3ad906238d4082a040602098104f482fb43dd2098503678296c14ae003700378232400821cd10fc08075436220f8106a081e0402021c410458871140a821f2d01f6875443f62050103118290402820853020186cc416da0855014680db40c8a1f990376827b413e500af8d4080c04015e1c410d888190409ce0f8100d886e040fa609e9035f81b3c1c5608c90f68804020fa706c10e6083804104207d307e04139e00820341001b827a40d8102db863480b6a152f0bc101d086e24152e04e70233812bc0d3d08ef8e20813041f02034105a0823bc0d810b438d4082a04184a0b430f5a83ad418b204590eba83b940d6a1fa502e482e14356a1ee500bc86cd4090603e7060c4120e3b720483065a83a443a9206f705ab828d43de209d103f08016402da0d7505a98293a16af0e9b06f98386c16ae0afb002c82d4c02150afb871a82d4c15f60e8f017883ef4059d0afb871482bec1f790483833a8120c146a0ee90df28206400b20d7500b6837c417e20deb05a9839ba090704830ea481bdc16a6062502d48399a09071ef103f0801641aea036104348120a1ccf0e67057180b940bfe01130dc083e0400820e4d016f81f9435d208e7002c83ef41aea1c35068b417fe0bfe0a1b06ba83ef406c21c35002c8345e1c360afb068b42b8e01960ae285a9c2f0416a600cb0489417fe10c208690680817fc07010b4385a1808d4386a0e9103aa81a4437aa08cd0d48824ac01c21f6105e080704377a061307a681a040cda1f350127821d20c271abd030983df40f7a0d7d000f8385c04c601968495c1af4125609650ed683a340f4a1ec9002680d0e3a9203428495c24ac3b721d4905de80aac07b20093054883884382200b7006540aae0556017d00a940aae140202010d1c8256402b202d901a68032c055501538f2e806f4068703430065424ae19e600f30727824ac1dd2081900a98193c1d661abd0500834840e4203e70179424ae3a920ba3049583b24359209cb019542f6e174a03e703d440cae0656064f84e480f9c3a41032b819587a9407ce04188195c28041a42032b0dbc822b41e4a0b610327823ec17b5032b81f383d340196032a84e5c29c412560201039086f24179209c90090876143a3a09ca8495c28041a42092b0d5e806f407cd0b43869081c8416861db905c181a54352a0a9502ec823640af21b210590874e41ab20679014a87254192a047b053383ba43a920d8f03cd810c401921ae901b08029c143601bb0e0a81c6c12850a67819c837c417e21ef1053381c1a08f700e10fb082f04382a047b060a42e0e14020b8305218114c106604c3007c831e4184e00e10fb082f040b5a047b025a4130e140204c3053580c9408f20dfb0529420ce37b20bd905354114e3b5a0e8d05354309e1402020106138130c14d60479032f837ea14870d79013c829aa17070201039083e840f4203d904008013438f20879068782e0c01c21f61023d81e32049f024f05218114c10650a6b8261829ac05f203290e94837c439f20cf9027c823e407a60c01053c81c041a520e21067083c0405421f11048883284176a051d0656814a4125206a7007087d841782002d0753827bc12fd06a7835382b9c19f609ef075d433ee14020d2104b281484124205590292806b4186a0665066c875e41d4a0a650774803241b820a43067d87a4412c6051e8573c2b9c13de0e468353c28041a4206a7025b811bc017207790552804d40c2a01bc8353c1c840e3606a68535c28041a420a6b01dd833ac01720779075b82f8c0e4206830548838843c2a0a690f14837a4160d0ceb86758059c1b820a650ea480e4e07260c2b056940eee07760451037381cfc140207210ea480e4c11ae0c350332833643af2027b04d74151e06820b408373c28041a4200b903bc875240dce068302a382acc15220e210f0a82c1e160e01bc8373c1b9c15220b5903578388419c20a69077c8256c3c2103bb85008348407760f7903bc81e94174a03a50456806943a920783021883a8c090e1ea50327826940b52055b0609c304c09960beb02b84193e0c9e08fb847d82fae15220429071083c0414d202a5030480fc417d5078383c18383a0777) (ReplayFast.packedGroup 6 0xce50e4887f8434620495034c804d4063207eb02f48141c0f2a0dcb0178801841e2a0cd703ec81184161a0215063481b840e160dfd0d28805cc07fe0d6b05638010402ba0f8103d8822c4388a0d6d0649405ce0fca040700b981ec2143f0a0106908287c0f8f0a01010081f1c12b2021d035a876b41af20c79016c87074069a0a8d067980e84371207890edc8112c01c21f6105e0816b4096a00eb0d4080c043a9205a901cf8373c135a1ae901b08052c10fe07df043983074030a1b1104158710414ae00a904f48225c16ce03fd0efe80efc08390a4b8394873741bf907c78500808040f8e0eb50302828143a4a0e8d013c811e439b21b8d036c80c9c07421b8903c4876e43a920e9b071f837ac14961ed90651873e4129207ef04338251c1b7608b501b0837040b52083b05cd824fc12b50ca38479803843ec20bc101c6822d435d21a8102d480d841076014b065182324362201d504158710414ae00a904f48225c16ce017d02a680efc129907c783e38333c17e21ef1071a81b1c07ce09d28363c76e40d8e1c3501d0879f2199f1d4905a98333c1c6a0d6705ed876e4181e02010109838bc157e08f304f783a6c1be60e1b0ecc81f9403d207150d7482aa435520407007087d84124a058d048687f34132a08ab013086b4410820a5b052b83e041a8207810020824b416121a490faa800d40b520a9f024a8302c088e06e10019875b41da20669065980bc2088f1a810180804640c821c4102238182c1512085504b98040403aa0d7b058842afe1c5e08f3007087d84157e09ef074d837cc1c36091b036780d840b1a090d04ca8092c006e01830370875b4153e066901cb80bc219671cfd0d4c80f7c39ba0891065987f82072f1cfd0d4c80f7c39ba0729044887f8405220cb30710817f413fa01fc80c1c2a0403060396806dc73740e5200db06a34060e199200410e6887e04015a0f8106a081e041c0204c104ea8098407121d8906c483aa438ca1b8104588150419a21efd0e54808940f820f2d00c186a0404020a8101808193415060c410734834641dfa0771000083194388205a904318040401861d2d033480bc406020cd50169802a439fa1a9904f98050412e602b28169c260405a6030104c080504384a00fd0e1682a241b321b31037e81d7404aa02d50424400de150209810d3483cc43bea072d0df680bc41ad60037002087344015a0f8106a08380413aa02610458802c415620f2d06208090411360d5501bf819da0497024b0370875b439fa0a9f0334813ea0497020102d482a7c092a069901258302e003207510ff080a4410220e210108811940c521e150f82873f41a8604150046808541815024b85408092c17ce064105408690439fa0c4105658098435a20841004883e041a820781002082c2434921f55001b80b6c0c161d6d0544819a410aa02f10d4c80c0a0d9f1a8104f482fb43dd2098501b081634121a099503678296c14ae00370020873443f020f8106a081e04036209d5013082e243b120d89075487d241162054100ec872a43e5a03ed0549871040c821b11051d82a04047606e10120875b4188207710e7e8350c00310a938d4081b44148202c90549835dc0c9a081504f6877340c960201054082544006a0ed50f16873241cd20d19000087be405e20c070eb6870240b5e1a990e7e42a4e15260a810180805040a6e0019037682a143ada0d430e7e42f6e15020bdb01f38106411321b250e0c873d435d203a10dc481e2411e60e9b06f98386c01c21f610e8c801fc11161a81010082a041b0e0a57001b82b0c388200410e6887e04015a064107c0835040f020e0105c4822c401620421079682a6c15021a89067a838e41daa0ba10dc2831041cd207b3004587be405e21a69001d8214c357a06e1020a82cdc1e990d878efa802a418d20d870d5e83d34001a0201054082cdc04fe0241022182e5406820f810130821bc1882099907348339401160c05027dc0bc4353204fb071080a441b061fe0813fc6a0404fe0b95022182344148a1c41005d874c2166f0951071c86e141c521c09059b816ba04ff1a8101a0810841f020781026087e0404fe1c40803fc6a04150206d100488290400fe0a2d00ca86ec418d61df506348361c357a0f4d000681f9c0d320669017886a6406060c410d20808240ffe0cc88181c0c0404c21ad1042083e041a8207810316825a416121a490faa81644028204610159803f402020151019780c0c1c7502b3818081c8405660a89066a81d7410920795041741f9e0402000104148177412f607e702714361e18d21abd06a183d32199f0ccf0479808d407420d8706da86e64019606568667c6a04060200e10fb08070405ca0ccf01b2812a417ea0db50d928249437320fb50d748181c350200af0425828d413a207e1000e87fb4088608d10068810fa10971a8102d48052c1096087306c3876d436220df30e208295c015209e902a58225c0ad6001d003d87fb2199f1a81054080c0407421b8903c483a6c1be60e1b04f78333c089e0e270fb283d9435fa0afd017e869d416ca1c1902c68176c1192048f0d74820840d9e0f810700827a404c21cc106d586ef4188206c106a18082418f90e278d408389c09320899059a8265435d20363036886ec43852006f0663823bc13d2014f05a08232406821d410222807541f020d41015787194044a0c650643423be1c8208ef059883cd4115606e902678330a11df0e4103de8318411dd03638d4080d8c0b360e9f037483cd419961c41026083e0400821e410d2081ef40f1e08ef86a187cd206c71a810efa827a418d2014f03de87cd419460d43079a80d8c362208ee81b1c6a04060208c901a480abc1b020f5501b1871040982070307c0838e40a8d036383208234406c50e2781808389c14021a8103908188c39ea04190e8c838cc0f461a810540804ec35020201054081c8401520c690d5e83d341a86000d044b871040c8208d1027381b041f020421013082e240f021f8106648090418ce0c4104cc839a419ca0001060280bc43532)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2501d08043c11e6093b82dd8059406f20b850732819941275056382b18059406f20e6505a1822020ac7056301a1826340db20d070e024158e021e0563025d82804040205bb011f81d2c1d6a0605050281a3408f21ed9032f801da047f06d905b74158e06ea1c0502b14202e3b7209c685d7c37c40d2209ad02c687a943be21e4d06c68005a138f09c7012882ebc1016023f0492822041bb206d90546812040435080b843280e141a150baf81d082ebc10160a0106908224c1ef200b90dec8019417b21fa504e481e9410ef1ba5043b4271e07b2080104e3811fc3c99023f8128808fc0242064e811fc2804047e1a39007c8342a047f05bb03af8342c12ca016501bc82e141cca0665011f81e2a084f04270edc80704174607c7043281d34031a01c901c281f143cf2034285d1c7ee4133a1e8d07d287994109a0e7901a141f1e0f8e06a105d182dcc34f2074e85b9c2dcc12ca1dad074681e943d92004d02c6817c4139d0b7383a7871340d3a068d0dd283ee41cca0b730e8642e8e033a098d00328772402ca044d04bc80d0a16e705f105b941d3e1a42072107598393c0e9e0cf3007982e8c0c9e075f05a14393e0e3a0e4e83e3c22041bb206d905468020416ea1fd904ba8120404a207c68213c79f417521abc82ddc0c04130205e504f280604108a00450f4080cd40b2a0d7900f2809e43dca0ba50764830d438f202950fc2816ec01c21f6105e080704084e1fa907d481ea4046a03a1020582ea4095105bb81a18005c1a1607a905eb816ea08ff05f1023f421de115a09be83c5c1e2c10ee0017049d421de03820d070f1041e2e0f160bd7043b4005e140203290e94837c409fe016501bc8799419b21d79075282f5c002d04ff827f80d7c0be6098d0f6c82f5c35420326827fc13fc1d6a098d0f4681a3404f20479036c87b641dd20a5303e74003e024a09e305eb4043e12ca0765074687fd41d560df101e9816340c5e0365035082f5a144705f705118082c00fa0e5d029a801ee00f6093483a5c2f5c0e960c190e0c8043a0e970ed903a58003c15c502338d4080c04084a0825036687f143d3a1b4d0119823cc1a160f9900648003c1b1a0ee90d748760414c20b81066083e040f020e01013087e043982005f06e0878241f8a029b072281a0c0e36040f075e408ce06d202330685811aa0ac70c1900874086e0436047e84e7c0d94139e056285b9c2dbc15c60b730f86811fc0aae0ba90087c1ea439ea010e823fc76e408fd0ae38e8682d0a16df097503e34043e0132093a8449c76e43d82047e849dc28041a420b4303e3833643af20ead044080e8412761e2103c486e2411260369008781c8416e60b6e83e3c1f1c139f1db904e7811fa0f8f08f301d086c940f8e0ae301b4814cc13cd0b438612808fc1686096705098342e3b7203e684b3c259c3b720d0b02e5408fe35220b4301b4808fc15c60b610f8682dcc0a9d075f85008348410ca0f79005c8019417b21fa507d281e94374a08ad04df80e841bb21d4905eb80da40ebd09bf8ea4812cc17ae036904df82cfc3de20e930609823ec0a2d075f8390870d4352209bf03af82ea4167e0aeb05b982e7a0bd701c107928341e17520bd68259c3094074204b30fb080704034a0f2505eb8341a075f072101d7837440a520ce1078081474165205ea81d7c1c84075e00db0d4c878a407be1b19004f8292a01b70d21006d8028205cf07210173808040e421ef90f14800043ad209d682f5c17ac3c51071b81e081c6a17af0a8104c082d0c389a020d0e06829340d3a068d0d4e86e941f720e650d6682a7434f2029d064e8010c17ae097504bb875240dee06370774804cc189e09d103f08103402ea028705a9806ba026702350748815d435d20133016f82d4c053106378e8687bc4189e0e9102ba82d4c0c6d0bd781d086e240f120bd684bbc0d843a1a1ef10627870d417f9004381f380262189f0c4f05eb8010a117f1bfd045f8025217af0c250ea481bdc1afe0e9b070d837ac1be60bd7047980a64013200e10fb0825dc06020aa30180871443a1a1ae90315816a418a6020102d4818ac0aea0a9f0602817a405e2090b020681ba414f60e3900ba870240b5e1a9905fe42d0e0402072105a18287c1f4207a1062683c74019a1f4d0d5a80f641002004d0e3c81c7410f21b1d058e802041c9e03a10dc481e243b7209bb007082f04016a1d4901c5879341a7e01ca84ddc26ec3c9a0a71007b834fe1c6a1ae9069f8216c38220dd1029483c3409420e21067083c04042202a10f8883684122206510e5080d641522029102e881c04063a07cd05508002c156e0d0f06e0836fc03ae008d073e4287e1402020103908287c1f9207c90de482f2407920dc902e48272402421ec9076481b2435921d1d06e6812040c9e03a10dc481e243b720b2f0ef8836dc35d200c703b082f0406c201e707b081c6c05ee038301e086c0418d200d30e088374405ae0e21067080a4c3b420da1065082ec405220d1d00a882284023a022b0d3082c9c0f3d00d386908028401a60151020880a4c0f6d01e782288782403ce1c1106e8812841c420ce101508368419420bb5028e81c6415420057045086c0418d202d7050080a4c07e501e786908079c1a4206e903dc869843f4206ab04434031e018e0dc107b086ba40d96030101b08136c029e05a9033380a4a018f1f610063870441c420ca100db82282143f0201069081c84143e06950d4a82a540bb208d9006c815e43a720d5900bc819e4052a1c950fec80e8437120789031c80a44046203f104728388419c20f0101508700418020b510d5287d640aa200e501e9815ec0f36096a850fc28041a420a1f04b2806b416f2037905c2830d40cca0cd90ebc83ab4110203a10dc481e2403e608938edc8752411260a6505e08243c1aa603928449c36c4112605a9036d86994010a0e35039081144126e09530326802ac1d4a092f010081c843c520a690d8c82ca4398a0e21067083c0404220d710328873c4090a0a910148825ec176a051d030e81b943c3a) (ReplayFast.packedGroup 6 0x30102dd82dd4019201190020873443f020f8106a081e0407121b810e5482e040f8205a90588832a403aa0101017680e040f32081901de4338e0b760431067182dd4019201130117804621b8f05bb009286ba41b8e04310577803843ec20bc1066482174036a00410e6887e041f020d4103c083aa437021ca903e08044c02fe03610107405fe060205bb00bf4083e060205bb01074371e0b760dc705ba803241dd2001b0020873443f02002307c0835040f020ea90dc0872a417021d61075580c040b7607f68577c2bbc3d220cde8693c349c1a42072105d981a54352a05d9046c8036436420b210e9c8356402f21a790105838d40dc60df1047c80f4c06720c010380838841e021f0105eb81b0a0dc706e30e0a81e2c182a0bc103cd82f5c06d20c2f053881f2c068d06e38fb081e6c0dc60d3906838167a04171c3501d081a443522020a85d9c2ecc14460baf0fb082f04038202e5049d81d7c10160c17004981a341a161d0c860bc1724182d0093804983ad400b20d0b86f88342a012700930685837c40ec5075f835a81a740b5a075f025a4342e17ae0369068586a741cca1d0d043b81a2a1a170d0b05c283a9414ca1a650f788023a1a170d0b018380ecc00b207628183c0c1c0aae087785d4821da060f0fb50dcc836d40ebd093b8fd286e9412750c1787dc83d840ebe07608049c22d40f16038c83b1c7f340ebe0994843bc02641132075f0e8c4202e389a1ab503c681d7c01690baf85d78202c10ee0763006687d34100203210049879341a0e0c1683b1c08040e4207630ea48158a10ef0a01069083de401721bd905ec87e94139203d9043b42ece14e20bb3075a81ad43f4a05c905c286ad41446030700e08382c18310307800b82f5c0686030685d9c2f5c06d20bb30e1a80e840d221a91021342ece14020d2105d983de401721bd905ec8272407b21ba50456824ec137e03290e94823e40fad093b8fb082f0405ca01a503c58269217670bb305bc8048410020e65049d87d84178202e50d3281e2c14c9093b800b824ec0fc50bb3871a82ecc354206a10327833cc01e603e7002186c941a161b89065387d8417821d19004782262194f001706534288e0d220a2283c5c11440ebf0db10047823e40ebe03d9040081c741a15075f83af82724024206c9068541d7e1a4205bb03af806b416f20379061c819940f16099a83afc1f2c1a16075f02f58168a0f970bd703e54342e0f121ef105eb8342c1266000e8047c023c17ae03690727876e417521aa10ed481cbc075204c1022083e040f0200410076825a410e208410e248101c11b603ab0f26826b41d4a09ea81d5c08040e420bf101d58280418ae07730d1c874e41402020102dd81dcc1472021d05468043c37120e3b0fe481184000603ae84f5c75240ee70a01069081c840ee605bb04f58269c3d4a09e30dc4838ec3f9201a1023080cbc18d2000383708000c10d205c68197c75b404d2032f0e7e4269e134e0dd905b7837ac1be60d73070d838fc174e0e9b0338879c41b3e081704514269e14020d2104d383de4017204b2862bc048418720881075286e2417e20817062b4393e1c9e0a7f038b830940e7606a1025c8095c09821b09022083acc01e60cf305e18193c10160b4307c0835040f020e1b06f583a6c1be6054f0020803b41d3a08410338879c4080e095102688353c04020a810620800cc0d320a450000874c40e261e45017841c5e0e2e1d39069c87f643d82057a838bc03cc19e60bc3032781c5c07ce1b24838bc6e2416ee0717020c86ba41d7206b9038f8130408820f8103c08010401da096904388210438921d49071d87f240342081707a6809a4065e1abc8001c16ec3b52072f01d4813041f020041000140cbe1fb21cdd01974043e18d203af860e80ebc07f9080b80e08202a0e2705dd0d5e42f0e1e4a01c103af4023e06521d2906f88023c3c9a0bb387058393a011f008f009081b243be20e0b03274023e0fae0d2103908176411b21d3906ac8023c18020e21014882f5c176507d7810082f5c06d207d70d5081a8419e600f30000830041c420da105e18005c0e2507d785d781f5a1a4f09650ed683a340f4a1ec90026819e41a4e0df10348816341c16010e8693c288c021e0d270705816321a4f1ef105eb8349a102f0a8102dd831a40dc2081705538690415b60c408705c6a8417ad079783a880234082a07970705411ae35020301043281094104a002507fe81d340d9a018d0fe280724070a1b4d01e28771408d60c750479805ac3b721b8903c4838d41abe0b2b06c686ba41afe0361054b83f141b82048e86bfc09d418d20d7e8247c2a040b52048f07c08098419ce0c41075e8350c3f3a09f10481435fe1afe0a9707e2837040dc2085701c38363210af0a81053886ba410ae02df075e839140082024306ad875241f02010d0f2283cc41be609030178810543f390d7f8f48835fc070e036106c6423ce146a09e900f48261411e602e5007087d8417820e4507e2811dc06d20d3706c68285c04ea0ebd069981a6404021b8905f88386c117e0deb06f982a2c00020671078081774165202f10173809da08ef0d5b013a86e24070e0d8d037487e741a860ebc8235c309402d61db90235828d41dd21be5040c811dc1b1a1c750fce808cc0dfd046b8540811ac01921d81053082e041f020781013087e04080e05d70479c75240465016b868583e6214471c3501d086a441d7a07fd0105417de07ce03748105c2f5c06d20426856dc291415b5010f8e0c80704021d031f81f387c620ebf1bd904e481d7a1d5f0a81061283abc1f3a0bd68757c2a0413020bd70fdc874d4373a0b9d04ce87a341f4a1e65042680e743b3a0eaf007087d84178201c10172832643c321f19006480c7c024f1c35003e40c7e38a20c5102dd80c7c024e07c10105817dc1446078100b5837cc14aa0ad505f8873540a1a1ae9012a40c7e38a20c5102dd80c7a1d5f1d4901a1c0d0c15dd056385008158c01f2019d0ea683abc074208f28757c3abc11e70d0705464158e0ac6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1b8902538349c0a1a06e9072e80d841a4e1fb904ce87a341f4a1e650426839e4152e1d4906f983a6c1c360d270fdc826743d1a0fa50f32821341cf20a9f03cb801f214470d2707d2879941cf20a23018f876e41c6a0d270fdc8267434ba1e8d07d287a743cca1ff50426839e40cba06f30691879d4175207db07574348e1a4e1fb904ce87a341f4a1e650426839e41a46050d0d508241c0fb71e9101a14241e1a4e1fb904ce869743d1a0a5d07d287a743cca1ff50426839e4371209068691c349c1a4506f3869387ee4133a1e8d07d287994109a0e79007087d8417820c990f0c81bcc3cea07db0587810c40f1204a706938143435d21d4901b086a041a4e1fb904ce869743d1a0a5d07d287a743cca1ff50426839e40b520df3074d8386c153e05bb029a831a40dc2080706f3801ac376204d282ddc349c3f72099d0f4683e943cca084d073c819a405e205bb026083e0406820b41003e825441c720d430d4c8227c126905bb8d4080c040b760d270d2e829743d3a1ff5032e81b7c1a4e08210700873040d820b4101df801f2161f0d27058781c5418d20535003e8087c0a1a078901b0816ec1a4e1a5d052e87a743fea065d01998137c0c92082107c08380409821cc1036080efe35020d270d2e829741f4a1e9d0f3287fd41cf20e390dd8824d4388203bf046883972161f0b0f010fc15a4094f01a906938129a161f0d270d2e829743d3a1ff5028686ba41bce0b0e8379c16ec1a4e1a5d052e83e943d3a1e650ffa839e40cba0c25006482ea41d5e1e910379810c4043e050d0d74818ec016e0535003e8704403860a32810fc349c043d06f382dd8349c3f72099d0f4683e943d3a1e650ffa821341cf2065d037982fcc02260d110dc0816441f0207810f78837cc1ae60e3f05d3837ac1d360e1b0020821c4108203c30540826040b760d27051742fce1502098102dd8349c3a6a0b9d0d2e829743d3a1ff5032e82fcc1a4e1fb907d287994109a0e790f788386c1be60d73071f82e9c1bd60e9b069380b0a146705bb06938697414ba1e9d0ffa8197414660de707c08130437020a0305ad801ec1cb906f3869381bca1bcf0a8104c08714418a20d2706f34288e1a4e1fb904ce87a341f4a1e9d0f3287fd4109a0e79027f4349e3502030106938097410ca042503a681b34031a1fc500e480e140f8a1b4d0f3c829d41446046b017c837c419f204f9047c80f4c1b1a0c01053c81c0438ba0d290710833841e020211015083684122206510650832b43e0206e5029487874125206f7070f86a8402d50e1f870f818bc18ea03cf0218818cc1f32011701b9878241d7a0e45025f82b7a0def0ee903dc802dc18ea1c75037b834ec005a0597013a4349e35020a81069381834033a02810e40823d4131a00650ee480594089a0979050687ff4144605f701b48245c06ea01c1000b82ddc0aa609c682fbc13fc0bee1db906e3413fe1be20e1f027f4371e1b8e0a710f7882fc40ac603d7007087d841782085d00da8338c03de) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa23051a813fc1a4e1fb904ce87a341f4a1e650426839e4063e1db90253879d41dd208190df2814341cba093505f8837ac1be60e1b01a1838d417820201069381cda094f) (ReplayFast.packedGroup 0 0x1a4f0d2700938349c3f72099d0f4683e943d3a1e650ffa821341cf2)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x100000000200002000080000002000112020412009000020000000000000000, 0x100000000200002000040000002000112020412009000020000000000000000]
private def outputSlots : List Nat := [809, 1683]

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
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 100, 106, 113, 121, 124, 128, 145, 175, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 100 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 175 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h100, h106, h113, h121, h124, h128, h145, h175, h193, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 87 ||| neg 96 ||| neg 106 ||| pos 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b87 b96 b106 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 100, 106, 113, 121, 124, 128, 145, 174, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 100 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h100, h106, h113, h121, h124, h128, h145, h174, h193, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b87 b96 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
