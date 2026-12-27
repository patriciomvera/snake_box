import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(19,true,true),(19,false,false),(54,true,false),(31,true,true),(59,false,true),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(19,true,false),(19,false,false),(54,true,false),(31,true,true),(59,false,true),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 79724190736521) (.fork (leaf 114908697059465) (leaf 97316510998665))))) (.fork (.fork (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))) (.fork (.fork (leaf 88520954929289) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10671579283) (leaf 14698143899))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31338833174537)))) (.fork (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))) (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 34638307581975)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 1646665))) (.fork (leaf 48933166964805) (.fork (leaf 57730333745223) (leaf 48933166964745)))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 51132458639373) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 113813078204559)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639123456720932223631502) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 1744981))) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726246480931749908)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631495) (leaf 135804116164807))) (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018385) (.fork (leaf 53332690018337) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129722695761)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 2039929) (leaf 66528440393817))) (.fork (leaf 66528440164409) (.fork (leaf 66528305946681) (leaf 66527500640313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554745) (.fork (leaf 141303956283625) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4309319) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4211027)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4424077) (leaf 4407695))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4440499))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4407751) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 42333143965709) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 13745439023113)) (.fork (leaf 48932092846103) (.fork (leaf 48932092846101) (leaf 48932092846089)))) (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 128759233702948603344208010)) (.fork (leaf 95119232770189) (.fork (leaf 64325524299827) (leaf 64325255864341)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 65424767508503) (leaf 65425170161715))) (.fork (leaf 65425170161687) (.fork (leaf 93696104730988573316399126) (leaf 94300641405253634983526424)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362575921)) (.fork (leaf 128107132035269) (.fork (leaf 59928551710733) (leaf 59929625468997)))) (.fork (.fork (leaf 59928551661581) (.fork (leaf 130306155323533) (leaf 43435743043599))) (.fork (leaf 121510330785989) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 134705544192165) (leaf 65427989127267))) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 66528440295513) (leaf 136905775456441))) (.fork (leaf 136905641238713) (.fork (leaf 140204578889951) (leaf 4309253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260113)) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4342047)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4309295) (leaf 4325685))) (.fork (leaf 4276537) (.fork (leaf 4276551) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4325755) (leaf 4358525)))) (.fork (.fork (leaf 4358527) (.fork (leaf 4505989) (leaf 4473223))) (.fork (leaf 4505991) (.fork (leaf 4489647) (leaf 4522453)))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6ee02ee8677413b803ba1edd83b701b7435ba0adc02ddc39b819ba04dd046e006e87d760f5c075d0dae82d700d778757035740aba195c095d00aec3cb81cba065d0d2e052ee025c1c5d062e811702176005c1f9d07ce81e706e77c1738073a1d9d06ce02ce86676099c019d0f4e83a701a770d4e054e80a743938193b024e044e802743e381e3bc0e38363a0b1d018e0e8e83476051c091d008e878703877030e0d0e828740438383b060e020e8207400383fdbf07f603f686fb417d807da1ded837b017b433da09ec01edc3dd81dda06ed0d76057680bb61cec0ced0276823b003b787db03db40eda1b6c0b6d01b6c3ad81ada056d0cb604b6e016c1e6d0736819b069b60a6c026d0e36831b011b7c10d800da1fad07d603d686eb60bac03ad0ed6836b016b70cd604d6806b43d581d5b03560d5682ab40558395bc1958095a08ad00560f9683cb6072c1b2d059680cb074b706960296824b402583c5b07160316868b41458045bf870b030b4085a082c002d0fe6c1f980f9a1bcd05e601e6e1dcc0dcd02e6867302734039b0f66076681b343598159bc0598399a0ccd02660466803361f4c0f4d03a686d302d3701a60ea6835340a98329b04a600a6879341c980c9be1a4c0a4d0126871303134089b0426002687e341f180f1b86e302e34071a1d8c0d8d816306634131a018c1e8de0e8c068d0d4682a300a34391b064602468223401183e1b83c301c34361a0b0c030d8743034340a1a090c010df8783038340c1a1a0c0a0d0106c3818181a040d04060006e1ff40ff503fa86fd02fd407eb0efa06fa817d433e813ebc03e83dea0ef5037a0d7a82bd602f41cf5067a813d023d7007a0fba83dd40ee836eb05ba01ba875d41ae80aebe1974097500ba879d039d40ceb0d3a053a809d438e818eb811d021d400ea1fb40fb581ed06ed4176a03b41db5e0db405b50cda826d006d43d6b075a035a86ad41568056b872d032d4096a08b400b587cd03cd40e6a1b340b35fe03341d35069a814d024d4026b0f1a071a818d43468146b808d070d4186a04340835001ac3fa81faa07d50dea05eaf01ea0eea837540ba833aa09d5807507b541daa06d41ad5c15a805aa1cd5066a026ac11a801aa1f5507aa03aaf86d502d5406aa1d540d5502aac32a812aa01550f2a072ae06541a55052a8095071560c540455042a801507e5783e501e54372a0b9403950ecac1b280b2a199504ca00cae1e940e95034a86a502a5602941c95064a812502257e00941f15078a81c506c54162b018a0e8a834540a28122b8045078541c2a06141a15050ac0428382a0c15020a040af000a0ff283f940fc837ca0be580f9077941bca05e419e5c13c803ca1ee507720372c35c815ca02e50e720672f81390239401ca1f640f6503b2c36c816ca03650eb206b2e0564196504b28059079960e6406650d3282990099787190319408ca086400650fd2c1f480f4a1ba505d201d2e1da40da502d286690269601a41ea5075281a906a97f05520152872941948094a08a5802907c941e4a07241b25c1648064a1d25069202928249601241e250712818906897828900894384a0c2404250412c00483f8a0fc503e20de2e0bc403c50ee283710171619c409c500e287b103b17c0d88358a0ac501620e628331604c408c5006287d103d1703a20da282d1406883a8b06a202a2865141288028bc3c881c8a06450d220522809161c440c4502228211001170fc207c281e143708170b01c20ec2836140b08330bf04c200c287a141d080d0a1a8582a100a14390a0c840485c1108010a1f0507820382c3608160a03050e820682f02820482804143c081c0a0605868102814040a1c040c05c0808100a00050ffc07fcc0ff037f20bf901fc0efcf837e017e433f209f801f90f7cc1df00df21af9057c017ce1cf80cf9027c823e003e61f780f7903bc86de02de780de075e41af20578197904bcc02f03cf20e79033c0d3ce0a7802790e3c831e011e6087800790fdc83ee01ee7fc3770177203b90edc06dc816e619b809b900dc87ae03ae7035c0d5c82ae4057039720cb9812e022e401721f380f39e07381b39059c80ce074e41a73029c049c804e43c701c73818e068e4147202381c39830e010e4107200381fd9f07ec03ec86f6417b007b21dd983760176433b209d801d9c3db01db206d90d6c056cc05b039b20cd9026c046cf006c0fac83d640eb036b20b5980d6075641ab205581959c12b002b21e59072c032cc34b014b202590e2c062cfc08b010b200590fcc07cc81e661b980b9901cc87660366702cc0ccc8266403303d320e9981a606a64153202981c99e0c980499044c802607c641e33038c0d8c82c6406303a33834601464123201181e1983860186434320a180219f0e0c060c81064103000321fe983fa01fa437d20be803e9c3bd01bd205e90cf404f4c03d03dd20ee903740d74f05740174873a419d009d208e9803a07da41ed207681b69c16d006d21d6906b402b4c32d012d201690f340734fe06681a690534809a071a418d302340434801a43f501f5381ea06ea4175203a81da906d4c0b50335209a900d40f54f0754035486aa4155005521ca9832a012a4115200a81f29c1e500e521b2905940194c3a501a52052904940094f878a038a40c521a280a290114c38501852042904140014e1fc80fc903e486f202f2603c81dc906e48172067278272007243d920ec806c90d64c159005921cc906640264e08c800c90fa483d201d261b480b4901a4875203527e0548194904a48052079241c9303240d248292404903893831201124109200481f8983e201e2437120b880389e1d880d8902c486620262403130f44074481a243510151380a207224191204880889802207c241e1207081b09f05840184874241a100a1209098042078241c1206081a09c141004121c0906040204c101000121ff107f803f8f0df805f880fc43be01be205f1867c027c403e21ef00ef1c0de035e20af101780e78c19e009e208f100780fb8ff07b803b886dc416e006e21d71835c015c432e209700171c3ce01ce206710d380538809c61c700c710238821c001c787ec03ec40f621bb00bb101d8c3b601b6205b10cd804d8e01b01eb1075881ac06ac60ab002b10e58832c012c7c116001621f310798039886cc60b3003310e98834c014c704980098878c41c600c630d180518808c438601863c0860106200310fe807e881f461bd00bd101e887740374702e80ce88274403a03da30768036886b4415a005a3f0e6806688134411a001a21f5183d401d4436a20b500351c3aa01aa205510ca804a8805461e500e51032886940294780940714418a2045008510028c3f201f2207910dc805c8e03901d9106c8816406646099001910f4883a401a47c3520152202910e48064881246089000910f8883c401c470d88058880c443a201a2302880488804443c201c23c0c2034220a1101080e088304604100811000887f803f8703f00df082f8407c03bc306f002f08678413c003c3f87b803b840dc21ae00ae10170c39c019c204e104700070e1f600f6103b086d802d8406c30eb006b08158432c012c3c02c03cc20e6103300d308298602601c61063081180218700300fd083e840f40374305d001d0876841b400b43e19a009a100d087a803a840d430d50055080a843940194381280228401421f200f2181c806c84164203201d21e0d20052104908048078841c4303100d108288404403843830801084104200201fc183f001f0437820bc003c1f8770037040b8219c009c100e0c3d801d8206c10d600560e02c01cc1066081300230600c01f4107a081d006d0782d000d043a820d40054104a0c02803c820e4103200d20e0a4002410e20831001106084000410fc083e001e07c3700170203810ec006c0816061980098100c087a003a0703400d4082a0405003903064002408220401003e03c1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27c90ec38215c1305356984008300415fa16a31208859e42c060d4b05dd821ec2fd6174b0b65877e417f20a1b0565856443ec61d81061f82a1411820ced04e887d047f820c7095d4c30042dfa3aa9046087d042e0e15870f838761c3dce085704c18ec04187e156d13d84eaa610020afd0ec08252c15960d4b0b658272c19d6087b0ff08580c3db208f89794c30042dfa3e2905638271c3e0e09870b838765c3bce1f4104c185bd47602208904664f8a6145216290f44888a443921f2517e88257a44530c010494831942cca095f04cf8a0a610923029848482c247c013fc98be38561c61e21f4093e4c75cc2e0e0a87170887c1c2d0e1e33066b82f5c1216175304b94c7266242156890e4c5a6c1196161b19104db262d4616029364c300412520b3919c48b124769209450fdc87c9c114e1f07064382b1c110e0bc705148c1c42c513b498b7e8de8413060a451c84831942cca095f04cf8e924158e15c70f838761c2bae09d715844e92618020a290b148269416123e109624c91246f4239809224c3004128a1fb90f938229c3e0e0c8705638221c7713162915c4c5c243e813389860085bf43cc20d61051482b1c138e15c70f838261c3b0e1d970aeb8779c13ae0983158487e14128a0d45058f82fbc73023b010fa688226187e1e6d0fb18c88418363b0992588344a56130a451c8485994133e398118f082b4c12e53909860082bf42dfa257105918228c2d4609a30b01876ec17760d4b0ba587e6c14360a9b0b7d857542b321fcf04ee8f5c475e21e6106b0828a4158e09c70ae387c1c130e1d870ecb8575c3bce09d704c18c7842e9a08c304b94ebc64ee22af197e88cbc6158e15c70f838761c2bae09d718f082ccc3ce530f18494828a42c5208490f04855a24ee3095f043c87c943e4e1e8916084f5c664420b1f0adc89b824ae320510fe78b6c43c8e0d470f8385a1c2e0e1dc70f638f1c254e30b790efc8d38415d53c71846e8300412520a290b148798460e31f410f048fec61892156897d8c7de46d220b7893d8c2bf43ec637011b50825ec3db2386096d8c200412da259118c887de416f216c1066c8a2c410022e9104508e2c43e4a095f0adc82c7c684232209258c352c12f538b192108326a516308010b7e8b54419da0c3f1748822843e420aa113e882fbc11ba37a104c18300468621f4105a885bd449c20b1f1d1885c242c513a31856385b1c3e0e0c870ee385e1c578134318b838221c3e0e0c8705638229c10f22fd18f2482374145127d1857e8dc0471220ad90f6c825ec2af61d7b05bd8352c2e9608cb06658326c3fb61e3b0edd829ec15f60d2b049d823ec2bf60a5b0f928580c3fe215d505e1876b4135a097d0b3e857343fa616ed05f682d4c3b652d518494879c412e22d110ac88221c150e0c870b438229c2f8e1fb90698855a411a21f51061f8e24417dd245186768e14619a209709428c23b42e621e709028c20042b3215d50fcd8316c1a9608cb04a585bac3ef22d91847087b843b0125918b908e6465d22299185bc8c6462dd6219184658fa463af60b129748c9a44162536918b60876024d23080104bd875ec1a9608cb04a585bac3b0216c10fbc4e2463ec62ce11b804c2463c920a289048c2c242c520b210b638321c2f0d3b1186a582aea5623174b050d4cc4614b61713066582dea5a230c010f38825c414c21f411888c2d4455c20bee9f08c7d045c231707054387c1c2d0e0cd705eb8884663c21e729e08c765c58233d2105144d04663c209729208c2bf418361dbb0b0187b0c11093fe18670827843b0137e18f8385a1c2bae0ae71af04cf862baa23e1852d8f78619960b7b05894d78663c20cb492f0c2dec73c315d506658296a63c31d730f258592c12152ee1930085e5a6dc31f070f2349b8612be0bd304524ab862b22175118b08b88279c308c50b124b38675421ff89a70c5d2c3fd524e184388274468421f049870c5a1c2f2d20e18ad385a1c3f0d2f6184948791c128e1f0706438771c134e1569054a830126ac31f4104c18e5862b0e1d87042b4c586187e157b0fb185d2c3fd61ff89330c7c1c3b2d3a6184aa855a254c30afd16908770c16261d8d0ebd8232c15b538618b018a1861a961dba9830c7fac40c3174b1fd0c55ec16252fa184e0859426f430c0104948765c2f2e08570f8385a1c3b0e1e47056385f1c2b0e1f410514858a42c4227209b50c2fe42e263aa18ff585d2c2af532a18bc1876ca45430c0104948765c2f2e08570f8385a1c3b0e1e47056385f1c2b0e25c09390c78247d813b218b24828a256430d4b064d4cc862c521d971e90c7c1c158d2d2185898221412f60d4b060d4a48648421dba9890c7c1c3b8d212185148f8863f1215689710c2d442ea20bef061f831146e01322184228221244431f6d1e804f0864842094a9610ce08468430c1b1210c352c5041382184e88c0825043097b05894c0863c620a85058f4ff063c8e2fc18f8385c1a6f830afd0b918328c2c052bc1849482d44164208710f04834c42ad125c18514858a43e821e0905a88fb062ad20d1904384db06190e178705904eb063c5215730eee82f743ef93cc18684855a2598333010fc687e7416e938c18f14855cc2de61ef30bd44fd063c52097f0fef85ea24e8316fd0ba1824e256830c011f20858a43d8e09c70b438261c1a8e1de704b88788411993e418600858841a42264184b88d60411992a418494825c43ce208d11620c58c42ad1344186008ae0414521ec704e385a1c130e0d470ef3879c42cc21f4c95c0c300418c209611ec0c79c43e9a358186a385a1c2bcd39818b7e82e8c3b46098290c0c30043c8e0ac70f388318414513a818b8382a1c3e0e16870f2382b1c2f8e0a290b14824a412e21e710f74834642ad137018ab687d8c2e253b01867687dd4119933018eb68568c2f193d018600824a43ce20971049882cc46203175104688f8063e822e018ab482a1c4c0316870be34e8062dfa1d730fd18298c140a1e1e9600c232c175534018400878a4129615ab0ec0826fc2f51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16150af887f124f6b1ee71ddacbf043e812bb5939a8ced612960acb06a585b2c12f6087b18a24e6d62e0e090d0fa04c6d618021ee70af387c1c2d0e17070ee38351c54821f40915ac78a42ae63915067e823f4127a28b58ede856f4416b17a90af987eac2d960c06939acb64410013b359a6a89b54446933358bd488cd6580217ba9e9ac34942e892d358f14855cc2b5617fb1f0a85ea2626b08010fb085b843b012e35840b8321c13cd26359f1087d02746b1f070ff34a8d662422da4991ac84542f5122358bba82cb43fce08170f838321c2e0e1dc70b638279c5baa0b2f04008fc5416461ee104708f75678421d8096eac24a42dba0b4d10ea8a75617321f990ab44875618020a290b1482584571126d5849a834d412e2094706438205c7b492cd585728ad5269ab3d551ed2493562c92090d04ce4a356190e16c6986ac200418ba15c904e485fc413121d809daac232c2d552b5584ee83164688232a49eaac24a43fce08170f838321c3b8e09470b638279c5b4a0971049a835143c3e339505f4855a460aa0d4b0edd8f1147f2a2964982ac25ec472a0b129fcac25942cca0b2f052f82774572b09090b144ce567b2a239585918fc527b2b1e29049482c4c12f60d4b0ad58a5942f5209650632875a4165e16df0ab48277410920a289e4ac30ac3c560d4b0b65876ec2ef63144984ac2724103208fc9f8ac5dd415ba08cc9b8ac5ea43b221d809d8ac5d847fc92b1586008244414221f409e8ac7c2410512d158f1585b2c2ef60b129c8ac31741a7a0cfc988ac5dd412592115849e8f856177a15f2970ac20043c521dbb0bdd821ec1a9608cb0b65830ac17560acb04d8856c41722179118224ff9618021e290ab98344418221e11059787d042b3209650b838221c3e0e0c87059387a9c3fce1fa71bd28787c7b4a17b10ed88c1e417d239651e22876ec2f760d4b046587e6c12f60bab040385ea4122a15d504ca82e14153e1f95068985d8c2be5396592108a59610020afd04a5876ec16261d7b046585bac11f21f790b6c87b643b0234658b5c8580a48cb0abb04dd8a1961a960ccb0edd82dec62892fa5862e833f26f4b0cd106a2858143c0a1f15069c48e963e7a15f29ed2c5dd416592da5849485e6410b215689cd2c30043c8e09470f838321c2e0e08170fa0823d42ea20b2c9952c300475022b410fa04b2963c521dbb0bdd8352c1196086b05d58e4942f520c510b7449c961802162104908cc96120a0a350b024f4962c062d258af985eec119608069c92c78a43d3209990bd4484962f523e259210856aa5c4b1e291b508201415f215950bca85d142f522c2585b482712684b080114108352c129633c50ec08358c15c237c58b89823e43af62bc5846585baa678b0801057e8252c3b761d810b0182b842d7217f50fbc82bac2dd609eb0ba58232c2d96095b0ebd87b6c6e022cc09a62cc64411f124c585d08cc02718b0a15056c8fd142ba920c58ef4855a27e8b1f9b062d8352c11961dbb0b758f11416f1234593c2875ea7a8b15ab05d58352c1196097b0bdd8c516788a0b1290a2c352c3f353e45943087e6a5c8b1f7d1b22c76f42f51264584ae833f2748b0d4b04ed87f6c199a09ac9e22c2bf4114636c89a22c580c488b3b090edd4e11612f60d129422c5d2c2fb530458bd4857443b013f859d88876ea5f0b3de104dd4de16112a1de893c2c232c2bf53b859a7082012570b089d058e4ce1616f60ccb04dd4f61611961eba96c2c2de4194208f892c2c2a543c09398586a58306c2d0931858600824a414be28290b6f4da16180209290b7e875cc3d2609930ec98797c13be308505148a0a42c513085860082b1c2d8e15c70f838321c3b0e170704b38275c3e820a730584878d414493905856387c1c3b2e39809082cbb8473013e058ec38215c730136058600878a42ae60ba90f72827942bca1de5043b829dc2d1e098f05d787ebc2bbe1ddf049f82cfc2e7e1f29047982bcc4d922c390591829146f723cf906328257c73021d970bcb8215c3e0e16870ec382b1c7f913cf9860085bf471f22e7905144e3e6180216fd0f44825b442f216290b8487d042b0e1d87042b8260c2b06309104af8e2c442b21f2494bcc5ce443921f2490bcc30042dfa2e79856385b1c3e0e0c870b838765c2f0e1f4104c18c4442e860b431fdc82c8260f30c011880824a27f730c010b838ae226f73172119dc825b4584235b899dcc319412be0a491e088e6026b7308011d9c825141a8a0b1f05f78fce4145223390f63859342d0e0d47063882c4c2b22097b1830877e41a9616d904a5876027e731e8905248257c2e7236d89d9cc94e42c9a1649119cc28a416c20ac70f838211a4a730c010b7e886043ce21f0706a38765c2d0e09830f638579c16860a2904b082d32587327990b9085bf4148a3ed904af8292414520ac70ae387c1c3b0e1d970aeb8275c6bb2098296ecc22e45a4135d98eb98c78412e61e730ba9887663c66090a9f6cc319469b23b209b6cc20043e4a0c9b054d8352c2e960ceb05a58bec269b316fd05638271c2b8e1f0704c38761c108e1d970aeb8779c13ae09831d808560c187e156d1b2c8b0842c92090d05b04856615fa0ab914908580a6cb30801057e8228c2c061dbb043d8c7841a9616cb04b985c6c15960b93056987604133e09d90ae249e66180216fd1af48de841306158305228a06452321f4104608ad043cda2af104af8ac6441321f25045287a243da63c9985148b266158e15c70f838761c2bae09d711084826615fa0a9b1c5885d2c11460bbb0b014ac6610020afd055c832e42c061d81128cc21ec723316cb05654a4662e0e0a870f8385a1c158e1ee7066b82f5c145216fd17088c78412e608c30b4e85d327033084b0ff14a06618020c650b328257c133e3de90fa082a1c4f9233e98b4382f5c63c13de985848cbc42c5135e98400830043f0a094506a287cd4163e0bef1794822e43e72173904af8d5a457520c7915b487d0411821d8104a58352c3b9617eb04bd877e46e02165095b4c5bf42b0e) (ReplayFast.packedGroup 6 0x2da50fa8821c2704709831411cc78474053023855d8352c3b763c4497e1cf1143b760bbb0bdd8352c2e9608cb04bd879ac2eb6083b05d58201c5d860d1290e1c28c4101a09ac9761c200415fa157305b1857cc2b7a35ad0fbe895b42d8625829261cbfb4175538c391a1833f251870c15065a4c30e180216fd1d80823343e9a0983047a834343e8133438f838225a46870afd0ab9859ec12f60d130ec18fa0a5287093304c14c50e3c1a098290a1c330c6cfa0ad69721cf1145d061dbb0bdd821ec1a9608cb0b65830ac17560acb13414e10e2dfa1d730f738779c3e0e09870ecb8575c3dae098319c1c242c63c20a330f394b60e2b5a16ad12c1c2684101939838f838575a53070aa30f918580a43070c87040b4fa0e111608e29741cf1144a3231349341c840c13613a838600875cc2e0e08970aeb87d041216090d04a4858cc173930838eb98765c2f2e1f070b438335c17ae31e10485858cc3ce53d038ecc82c4c12f60d4b04a5856ac626a21039a96856c27c071f5304854b80e19a234ec9b01c25cc4c070cd304c14e80e12661e729501c7c1c2d0e1e470be38fbf2580715730fbe82cf46b5a15f29401c2c542d153003865e8262a400709bd0fbe4fff610020afd0b74878b43bda0c4316d64cff614260c7d0f238785c6bfb0aed04b8497f610023dbd057e4a7f611fa15bd0ede8a0f27dfb2da504388f774737a267d1e7e8352c12f62f7c9e7ec200412520afd0ad5857ac18360b5b04ed87f6c7f792f7d8f14824a442fa15690eb485ea43b5617ab0ba58332c10761ddb06668291445b9217d86988227c108a31449b3ec321c18ad267d8400824a415fa0bbb0bdd85d2c11960a1b0bad820ec17560beb0aed8fef67e820cf90666875a42ad20d31044f821147b7b0c8504d68770c1742080c9cdec76f45e7a2c3d06a5859ec12f626bc9b5ecbf74158d26bd857e88af411c61d831fee48af6148a0d129e5ec7cec15763f3c9a5ec55ec16f6174b0665822ec13763f3d845e87df25e7b2b3d04bd8352c58793b3d861987aca567b293d05dd85eec2e9608cb041d8576c4879393d8ed087862527b15731e6e87df411163c450f094d8f62f4a263d85b38e8f62ece1f0706438239c3bae35e0961ec276c3fb6243d8666856b2707b32a104714a0f612f6305d06a58a8b27fbb0a4505894bf763e0e0b669beec2b941a1216290ef485b1c190e0c269eeec2754724a15ab0ed582eac2f560d4b0ba58232c1996097b041d85eec3bb60ccd116ecf4b416253cdd849482aec13760d4b0665856ac13b61fdb05bd833342b5a1dbd1fa0875a42ad20d31044f82114795a0b1292aec56f42be5395d8ede823f252bb1f9505424c57612520cd10fa8823fc147e1568932ecb69448a13a5d85b1820b254bb157304bd8c1741a960b3d0bfd857ca48bb3925047e4e17612c6359c942ec330414a1305d84bd82dec1a960ccb0ad5826ec724a0cfc95cec33e41509339d845a8b69418e62d9d96768771a6b3b0aa30b894967615fa15bd0fc58270c3b59219d84ea8fa767c4a3924974ec35243b49369d86a5832aa4d3b08fd067e876f46ed9329d8fa8855a2453b0d4b1e4ec57ac18360cf904424927618fa08ed0ba6821f4183a1e9c9f8ec22d43ce52f1d8b168dc76508a16ba938ec7d04763b170705438561c3e0e16870ec38335c17ae0857110e4a4762e0e0a870ac387c1c2d0e1d87066b82f5c10ae1f5d110ec5bf43ae62e1118f0824cc2c660973180ec260c403b175304854ffb6100e2fed846585eec788927ed8494875cc14261dc7049387c9c2f4e1f570aeb855a45b4a31e104aa821c415320d4706a485a1c10f216d70bc28e0643ce52ced8f838335a69db2da50438493b62ae60abb04dd8352c199617fb05bd8a2b26edb1e290ab982cf42e7a20b499b6c5ab4715a1daa9eb6c7e2c14760ccb0583495b63c52173d0ee685ea4143216ac9f36c2bf43e460aa30b01876ec177617bb06a585d2c11960abb04bd820ec100e1573068982d8c2be615bd0fbe8773411fa0a8d0b5648eb63afe0ced1a164b6b62f821d749ad6c20043c520afd0ade823f43efa1dad054685cf42d8617a9042a878643b42080c9e56c276c3fb61dbb06668f4b2715b174b041d4a2b61a260b630af9482b63efa1fcd05e68344c4e5b15ad1d96cc53412f52b2d868a82fe2665b17a9042a87e2a7a5b312d057e4b4b62f26095c9a96c20043c521dd105e88dc52625b09ad068985b0c3b0616029b16c78a419fa3a2d8fb485722545b1e290ab9856ac2ff623a50bd44d0b6762a3b350ac888b34126a0d3518e685d44636a39a50f38827442eea0d5d05a6823342bea0b2305898e91412f531cd860082e041aba31b51206830042cc233f51b70879c2459b39f505978e334699b3d451c92493362caa0cb49c66c3004125208dd1c268787c15a216d110a682e642ad21dc70be387c1c2d0e1ee705438b9343e81294d841087602629b0d4b0fed48536701a364d1726c24344819364d8600824a43e821707054387c1c2d0e0ac70be3891367f620a289c26c300412520c590ba882344701a318d1d4087d0443021f070ee3855a454821f8906a3828a42d0e1ec698c6c2514153e268d05918da362eea08cc9346c2c4c12f6157b0ebd82dec1a96174b04658332c12360c9b0ff585bac14b6340d0f8382b1c2c520a290f448c43415b20a150b3282de43bf217050aea4c436168a3a0d18c2856542e720c650f924e8362e420a490b6f856542e720c651b6c4d03667ea240d8bba82d32701b0c01049487b9c3bce1f0704c385c1c3b8e09c7109087d0267eb39b5060048fd6784231349efac23342c521de704c38271a73eb159910fa8a3d263eb0c5d115a487d648ca177516d285e643b8e30790f8387b9c3fce092d0b1e833f42f3a090d05a64a3d6576a3f7506688787a7eeb175113ba8ddd612ca396493bac78a412520b23046882594788a1dbb0bdd8352c11963f15056e85c6c17561ee70ef38c6d43e0e09870f9a8771c3dae09730ab482e4c2da60be9052f85ea415b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4b0465825ec2f7616030ec18344a5cf70d0b05b18feec3eca0ce5064787c3c3c2a0ab904e28cf6c3e3616a30ba5855ec2e253fbb857e8ec74610634bb0f7e87b0c708a0d1306a5855ec3af615eb0ba58232c1796095b0bed85aac3aea0ac90f16822e43bc20af90528834546d4134bb8600824a42dfa33db0ac185a8c54c6384304c185c4c3c1a09330abd875ec2e9608cb063d85aac159217610ba687ed415ea1e430fa082e4c18a616730f878335c15ae1f0706438219c112e3a8304b382e743d3a156905a48287477b7089515edc2314144933db9a2282bf247b72b9b05b18c36c53b616a314c84e76e16920b9c94edc2bf417060a430b2185c4c2af61d7b0ba58232c179617db0b0385aac3c5a168b05648345440b530db857e8e1141a960c9b0edd829ec15f616031fcd8344c2af61d7b0ba58232c1796095b0bed823ec2c0e16ab0eba82b243c5a082d04568228c17861fd30f9285d542d160d53056c8816e3bc20a509fcdc344c3af608cb0b758228c16f12b9b8ab98ce6e53c63fed0af94f66e10020afd12f185e747d160b2319b1829642cb21e5906ac82adc3c1e17af05b7823bc2dde09010f80877f43ffa28cb18fa879742cba166f04b2897ac3eca0ce50ad787abc44361f7d0ade876f447960d4b067585c6c12f61f7b0ebc8344c19920b630b2982f1244371573059e85cf414fa27eb1bb6857cc3b2a15890ffd87c942e960a9a93f5c78a4172a30cb147585ea41a961589064d87c924bd71e291955858f4167a173d053e8b5ac619617a9042a8a3ac1a96166b064d82d6c3fb60afb0f038d62a51d70ceb0b8d8266c3f36097b0fbd857541a2616530ebc87d8c1992301296b5c24a42ae6376d0af982fa42ff61ffb06a585d2c19d6171b0fbd82a6c2df6165305e9875e4199208c905e282a943d5e15af0b6982ccc2ce6339d066b82b5c3e0e0c870ee38309c2e4e0967058b855a4112a0c891bc2835443c4a171d0fa8833d4127132ab8f14824a43efa15bd0ede88f2c1a960ceb0b8d825ec3ef6338b0ebc87fec180e0cc9046485d2c2d960a9b0b7d87eac17a617a90552875a42b5e0b33068987d8c16c608af19d983514178a1eaf0b6987c542ce6339d066b85b5c3e0e16870ee38575c15ce156918f08933247971e290ab9856ac2ff617a90af982d8c162a36cb1f65c5d2c2af60d129b65c78a43e36095b0bed823ec2c0e1d750b45878b4584a0d529c65c75ec671528cb84d18e92a619715ab0ed58352c2e96097b0bad820ec1a26080d0ee685ab27a971fe10ebc4b52e3ae61707054387c1c2d0e0cd705eb8242c63c230a29b25cc78473060ac69d25c568c3dda095d069d85cec1a9608cb0ad5859ac16b61fdb0bfd875ec101a338b053e8b00c4ada0d1299c5c55cc3efa15bd14564b62e65e20c289ac5cd6b43f1617e914c5c7c941065318b866582dec1a253e8b840082bf4524231911f128b22c6b6616590f2c82de2591708010f1482bf42ae61fa50faa8335466e63c2105898359418ca09650b32825ec2af61d7b06a585d2c1196166b0fed829ec15f617fb0f03831ac12b617db047d8581c15b6173b1179857cc16c60b3d0fbe85a2c3b7a1fd30bd48884c3b0229f30f3c85ae41742160304298310c6602095c94f9c2bf46de608530b0187fd4178536f3857e8354c12ba0a43057085de245e708010f14856f43f161f7d0f1e85cf42f523de30ec082574106615e1053a877d466013373840082bf42cb21e590bd782dbc11de16ef04b28f9ca42e708330fc54f9ce3d9e0c650ad787924166622729539c20cc3f1615f29139c5de42cca17610f57891ce3e1216d306148c1ce158e15c70f838761c2bae09d71dd9cc78414e52bb38656858b2676716530f29877b42c2a09c49ad9c20043c520afd1e1082c4c12f6157b0ebd82dec1a96174b04658332c2b56166b0fed8781c18d60b6b0acd8256c2fb60c7b0b0385bac2e760a5b10698af4c2c0638330bd485cf43efa15bd14f182d8c162a168b1109876042d721f7905bc89cd415c2095d1ffe8294c18a21fd89c19c2bf43b7a1f7d059e8a78c10aa3de30fc58570c73212bd38400878a412c632d30bd4876f43efa0b3d0f1e8a78c10aa15d51ef18cb8c3b021dd917718257265a70afd0b9e87df42b7a29e31a7182c545dc60a430b454834e14ba085d1d298258c5aa6173d0fbe856f453c6179314014b54e10021e290bd4876f43efa0b3d14f1821547bc61f8b1a098760274a70afd0b01878a415fa0b1304bd855ec3af60b7b06a585d2c11960ccb0ad582e6c3fb60a7b0f038256c2fb616070b75857ec14b63b131cc882ae42b861dc3045c87acc492617a90ede87df43b5a0b3d060c87e2c53c524938f14855cc1a52173d0fbe856f453c60c550f8585752762708010f14828042d721ff50eba82f0c3ef208b304e987c8453c61dad05b182cf43b7a1e2d0b45823a42f5122138428878b414ea3ffc9a09c2bf413a616030aba8df8a60270bc50b8a4804e2baa171505f882f126fc70cb30459857543c8617d905ec85c527bc708010fe88e4f43b5925e3847e856f44d3929e38ab98c78e2be60b13125885fea5dc70801047c82de419422ae38af08760265c72735047c8ddd42bb217149a71c78a415fa0b3d0fbe876f42f520b150b458214c1486095d15b1c9cd411f133639f368bf0a46c71f6306894f58e180209290478833c418520c0e94b1c57cc2ff6080706a58232c1a7617bb1be08257254c716fd0ee385f1c3f8e1f070b438761c19ae17970feb8e08a40c71e0d0499835343b3a0c1d04394ee8e2e9a0c7d0669825cc2ce61e4b044e87af4494539a384948765c172e17970f838321c2d0e1e47069385f1c6846156904a482a6259470a4b04854d28e2b2a16849251c334c3c3938a38fa98a28e19ae09729851c7d4c12e520a38b198242a7e471d97184187c1c3c960cd70f394ac8e12521d731f11855a468461e4706a387c1c2d0e15d70b6b8888a7c471d730ee387f1c3e0e1d87066b87f5c44473e0304394f08e14920a289611c55a46847) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9d043a833f46e3a1e2c910fc78a415fa1573103b8fedc75821f7d067e878b42b7a1dbd0fce8e1143d1a098d053a8352c1a260b9b0edd85fec2af61d7b05bd8580c2e9608cb066582dac11f616eb052d8c9bc135215f31fb7823e43ef2272717fd878542ba93f6f866a859941aa6227693b7c30043ae60a130408858443e82170705438ec743e0e16870f2b8335c17ae17a318f08242c19a62a6f8b19829ca64df246f1ecd489be70ba0c750abd8a1143c59246f840082bf440ee3fb70fbe833f42c5a1e2d1c22822b43d1a0a7506a58344c78421dbb053d82bec16f61d810b018332c14b63717063285ae4555f1fd305e14cabe18023b1d1aa78ee22595f2ff70b164d2be5f0a3d9a9257c2004765e15811857c22dc141e0baf0eb782bbc4e5f20771ecd4ecbe6f6e0b231f078d8bc6a5e0ae506174d4be5c5e20771d6082b94101e17370fe78cd8a5c5f0ae50b974d8be15fa157317478200c3e2608930b49877dc2fee08cf056787bbc3e7e0a7f05ff87ffc13fa0b7f0b978268c13ba2dcf1d8e8ac525b9f1eed13c785d2c16961dab0f8d8256c2fb63ccf1c60876f440ee1f7c9567c5b4c3e12354f0b144f33e100209290eb48f93c10a21e2d0fe085f04178a165f0b6987c246a9e1629045a82e647a9f097316a7cb6742ad1354f85638571c3e0e1d870aeb8275c68213e4f8400830043c521d810eba85c843c5a0c5105b4823a4123e1dc50b2f831643e2a16d30f848a23c621e162893c7c2cec2d76264495c7c24a417d20c5918c787b7c5f6e2fd10f048c724158d318f865c8765411493e8f8fe0878b25d1f328f0b918328c67b62a8f9fdb8c95a651f2077067e8b43c64ae17db0ba582cec5bcd288f8584820e43c4a1629146a8259a6e1f1ee7066b87f5c2e9a31e10b4e879ca7a1f168706a34b43e788a350f8edd8352c1a762de69487cac8412f5310f9dda82b1a421f16ed0bf64f83e10021fa511fb858043c020d011bfb8b03c194633f69607c2bf440ee0cfd1c228352c3b7616030f768931a5fef28450abd4dfde2ae616f30f79883dc67ef1eed13bb48fde10021eed16bb85d2c169617db05dd8d09c64ae2f770f8985fdc119e0acf0f7787cfc14fe0bff0fff82dfc2e5e1d810b6e85c8452ed20f78b598c1741a252f7795bb8328c4eef20771c63833f256ef0afd0b01881dc498e0cfc96bbc2cec2d760cfd0b598257252ef3b1d0b3283194562a165f0f6f83004763a2fb7058487d0244ef157304bd855ec1a96174b0bfd8581c2d1615f2903bcc62c13753fb79f6585f6a5f6f1e4916c54dede2e26097b0abd875ec16f6177b06a585d2c11960ccb0b658252c2b5615eb05cd87f6c3c761dbb053d82bec2ff60bcb063582dac3fd61f1b04ad85f6c12760c7b047d8581c2b9616eb0b9d857ec14b609bb0f158eb043efa0cfd04de856f43b7a179d1a138d79c762e3257191b8b0da546f313504d84c8de3dda0d6504ae4f0de119e38c0961bcdc5c70ae15910400878a415fa15731f2b8b75c2be63d9b0b01875c43ee21e75042985fb25baf08010600878a415fa15730f898224c152616930bfb8233c159e1eef0f9f829fc17fe1fff05bf85cbc71821d8104748314416d20ae50b9087714123e17ed0b2f8344418b20d45115087ed473023b1d0fa0820e441213e57857e855cc12ba345704498324c3d653257840082bf42d6a09b504164d15e100233970f144e15e10021e29057e858b43c5a09b5154b821743aea09fd19cbcfa2c2ae21d7105b885dc4166e160f0f4782e3c129e174f066785c041652302704274aa5e10020afd04ae879d42bda160304678e3043b0216e90b0a824543fb22d849b8bc78a44a2e15729d8bc20043c5215730f0083404782e2917128bc7b9413ca15d4948bc78a415fa15731f4585ea411260c93042887acc3c5a097504ae4f05e10021e29066a8ff9c2f5208510b7485f043c593fe7840082bf4167e16030aba878b42b821e4305598b79e3dda095c9af3c20043c520afd0ab982ff42ffa1efd13b3878047d1616ed0f728279411e615d506b28599412ba09750f29878b4138217ec9fb3c2004105a1dc10b1649d9e10021e290ab98b99c53c61ee504f285a3c2baa1d810ffa85ae417860cb316134b99e10021e29057e855cc11e63e8b0ab8875c416e217710fb882cdc2c1e1e8f05c78253c2e9e0ccf0b8082ca4109e33270ee188a9c19aa168b05598257413da1e2d0416832b418f208b90f3c82be413620bf9052848a9e604e312713938929a694f15d704854929e2ae62ffb047c857543fc21f0b10e38fb1c2fd927278fec8bfec1a2a15d49993cf89c5c4e3027189387f643ef21fe10fc88871a624f0a530f0a877127c4f0b791713c33542d160ab304ae827b4105a08ad05e18b09e18ca1fd29a13c20043c5217110648858b2604f27fb1ba38fd1c16c636c718c885c4c3af608cb0ae5823e415621fe09ae3c5bf43b2e0a5704c1878341a4521c795d987ac27d8f15cd0b58826b26d8f24c719ed8328c12ba0d3b0b9d8352c119617fb1c654931e2e4638c78689825743af608cb0b9d4fd1e2ae6296314f14dd1e2ae62b4705b18ce6a568f157316438d51c2be63b090bfd4d51e15fa3b870f7e8e1141a260d4b0abd875ec14f6174b046582dac12b617db0b0385cec3aea082d04ae822b42e460bc3045985a2c3c2a0d150fec4ee1e15fa33db05c18290c2e2638b104bd855ec3af60d4b0ba58232c15f616070b9d857ec2d16095d0baa87acc3e4a0c329643c2bf476f6310719ed82e0c148616430b898b4542af6174b05e585f6c2c0e1e2d041685a2c195a0d150528829e413613107857e855cc3d8615c31c228344c1a961d7b05bd82e6c11960ccb0b9d857ec14b6095d0f5987c2c2baa2ffb855c822e418a927fb8f2e88f6c76f60d0b05b18c7ec1a261d7b046585aac14f20ac898fdc75cc5cf60b231cc085c4c3b2e17970abd87c1c2d0e174b066b82f5c3e3631e10485858cc4ef61f0f06728ddee2da60a7293bdc785413893b7b857e855cc53c615f30f6185fec100e) (ReplayFast.packedGroup 6 0x1fdeae48c81dc2dba0b77065f8213c7b356491857b8253c2b7e3d9aac48c344c765a16aca448ca754125170918f999bc442dca1ddf0b1f90c443fbd6f11ba709ec449c220af704a7856fc4e5d7b11863b87a3c17be272ea588c32dc2c1e1faf053789cba86234e11053b8263cca224d11958a8561c7c0a5be0b288da584164639810b898765c2f2e0b7b0f8385a1c19960cd705eb8296c6b7d4e11b5f094044a4225a11059b855dc4e5d5a11903b9a5842ae2178f1ecd548461646171304bd875ec16f60d4b04658332c2ff6173b04dd9c04412ba08fcb408c32fc109e3e8ab808c95742ae550118400878a416221f110648834dcd2c20b232bf0d5c842e2567e18eb98275c3fae3382adf0dab842df96be1a9f0947841a220b76a9f0c5bf42ae20b3704278ac542e0e0a870ac387c1c2d0e1d87066b82f5c10ae31e11cc095082a3c30801057e85bf440ee3d9b0f5a826d42aee178f065f9dd84562a0b233570c5c1c2b0e2d4b170887c1c3b0e164b05198335c10ae3602ba70c2ad412ee0b8f139751386562a15871f028ec72d1c30801057e94e04e6c21eb504da879dc3b1e15df0ad19dd863c5217131f12825ec2f520d4b0ede92d863fb616acb9b0c2bf42ae658a1060187c4c3de61df7046787cfc17fe1fff05fe87b742b464860b4b0c5bf4d4c20b9906248b7fc14520cd30fa982b1c2b8e30830f838761c130615d704eb8a08ad4c309290b7e9118419a61f5315318c20c2ad209830fcc8342412662c990b145118612522dff045a87e647a9d48618f1485c4c12f6157b0ebd82dec1a96174b04658332c129615ab0fb587f6c2b3616eb056d8296c2f521dbd20d085d8410027ca10ec09aa8418ca16650f6f8597cb3431e49059987c242da6307330d0c3164105141a184009f2843b0215e13550831942cca1edf0b2f8792416662472b550cbb8c3ef254a10aea876542f2a1eb8be50c2fd415c21fd11980827343d5954a18b6c827642e2944a18432828542ba958a1a850822dc141e70a185d789cbaa14308010f149ac843e220c910ed48d2fc7cda572184bd8a78c1a9615bd0fed856b2d64349212c909f4842dca163f0f9994482fa43272f1f3687a3c129e2f8514f1856f411fa0a5d289056486199e173f1397524862e9e093f13975448612525821053b8263c3dba3abf05bd8332c14b637170b3283194133e095f0b6987c2416661e491839820a4116a0b990fcc8b53c14e554218f398b52c12e60a3313015608610021e290ab98d2fc12f6157b0ebd82dec2ef60d4b0ba58232c199616cb0fe587dac19361fdb0edd82bec2ff61e070f8d8566c2dd60adb052d826ec3c5652c10bb089cbc2be63e6d0b80832a42b7a1edd27a0985043eaa16650632831643f161f0f064787b4c2da61f090f249cb0660e60828a960c20043c5215731397857cc7cda1d7105b885dc42e020ca90ade87b74a18208fca460cbf7419ad70c194c587e2aa183724127a098504aa82166537a0c5b4c3e1d4f41857e856c43f2209b10be885f342f1a1df50b01935043ef208f90f5c85764172a6d418b8a857529a831f550632885caaa830c5930a087d542cca1f8b0f8787b4ce2831f091839858a2c2830afd0fbc823e4b48216030f6c857642e2a15d505ca87e543d715a418efa822e494830a310ed65c90617c2168d0ed68316414621f950fc587b4cdf0230730b14828a43e121e490f878323c2cca17390f925810619f23c9d14bc822e410656f8185c985b4c3e1e166505e282b6414f23c9cadc0c92bc111a7e8131c09f602a703172f2cc058e065c5e0ae52cc05f60615fa658104018300c3bee76810b9759606b3022a8f185798602b303080f0b9b87f3c125e5181861789cbac303768120c0cfedc684d7e81852e87a8c19fa33850b895da0652be1591145f89dfcf60216e5053b85a3c131e1ddf0b1f8344c16f60ccb04dd833f42f3a227f1d5f82dec19960a5b1b8b8599418ca099f04af87c243c920c2905638571c3e0e1d870aeb8275c6b7d7b018400878a42ae60a13063e8d2fc12f6157b05bd8352c2e960ccb060d85fec179609bb1d6087df419fa09bd0ade85e74557e1571059b87a3c171e094f0ba78333c3c020b290af98342c5dfe0c5919bf897fc3e6a17d504a285c3c5bfe40010f838791c158e1e17051482bb43c920c710647827442e7234a2a000c5bf43ae60a130fab8575c3c6e090b0b198292c2f860c1296ffcd53c764232ae92ffc75cc14260c7d19fe87c1c2bae30fe977fc2e4c2da622770f0a87c3a55ff1d730ecb85e5c3e0e1687066b82f5c63c22a6f04854c3fe63c2090b0b19829cc6ebe16d693bfc583c3f5e176f13974cdfe18020ab10408858444ede0a510fa0824cc1a2a17070543889dc3e0e168705c98335c17ae3bb2913fc3004102216110fa085c1c150e1f070b438335c17ae3abf05bd8332c14b609bb1d60833f42f3a272f1adfc24fc2e7e371718f08599418ca099f04af85b4c16660a729d5fc568c2e252abf9a5f82dec199609bb1d6089cba697f1713103b8eb047cd928bf8ab985bcc3de617f7046782b3c3dde0a7f1eef85d842b46080106008284c18fa171304bd875ec66be0d4b04658214418a2094b0fed82b6c123e1d8106a2831641022161105fa87d042f1a17070ae687c1c3c8e1e170576859c447bf09d104d64f77e10020c010509831f42b46171304bd8c17466be0d4b0bce8214418a2094b048f876041a8a0c5919fe85c843e0e17070fa085c242c521ec71bafc5a1c1a8e09171afe4ad7e2e0e1f4099afc78a412f60b7b06a58332c2b5609bb17224a57e2ae6226f110f85bcc3de608cf06798987c7d3e0cd50689825ec2af61d7b05bd8c1741a96174b04658332c2b560b6b0bed85bac13761e2d0fbe829d43d1a098d0ede8e304122a16150fec823e27d3f20770fbe876f4653e0a751fdb878b2653f08010f148568c2e26097b0abd875ec16f60d4b0ba58232c1996094b0ad582e6c1a560c6b0b758296c3b0217a90b7482b84141216650aea87de45c3f0cb90f9c831524c3f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7d04de856f4604d4169857e875cc1426163d059e829f453c6158b0fca85754df021f8b060a87b4cc08216730f7c8335c15ae1f0706438575c2eae0c3718f08242c13161de30ac18580c11722d2104fc82de2ff531e5d05b287b24195616ab06a58232c3b761d7b3c5456ea63c5266a90b9487ca41152173d2ad450ea63be215f106a9576a63f4a0ce50f57857c4138955a9954789cbacb531d730b8382a1c3e0e1687066b82f5c41460872b0d4c771c54c61f07067a87b9c1a2e1697066b8ee8acd530801057e94aa43d6a09b50501879dc925152a9a154881dc758142a9a654822dce1415ca9853291ca2d9530a510f16532a6b152087704b29c8a450c24228bc54cdf042e2558a99397820043c5270a98f88832449e5160a98ab987f6c2ff615f30ade856b29e535729059e90602ae5324451e2295f828e5308010f1482bf43cb20d5905d7875bc2f521d950ac487c92ba530801329485604175e1d6f1397594a6f4520801057e87ad4136a49298aef826fc1a020881103b8978c9c520a7d2c48538a664ae1f7d05ed876f41a963400bd14d08a41a961dbb31149c8a66e2e3c451988588a648ca6c28a114c7e6c157637173614ceb047b354c298400878a415fa157304018300c3e260893064985a4c2de61ef30efb85fdc119e0acf0f7787cfc14fe0bff0fff827f417fa177306799b3243f4a0ce50fb28597c3dbe74492764935c42f5265c98ad5876ac17560d4b0ba58232c2e360a9b0fa59f5c43b020bf104ec82f129d9308010b9e858542be21dc50b8d8226c1a9608cb04a58326c14d67d710b74821443b016cc9b064859741a2654c984bd82dec60ba0d4b066585cf42b5609bb1cae8e302c19308010f14824a416fe47710694875a42e7a0add232482c8c7302171305cb85e5c12f6157b0ebd82594190e168706a585d2c119617670be38252c2fb616eb0ab489cd411f21f79059c9d9243dbe758904288fa3aec930b330b2a835242f494649adf082594a4915a498ecb8c20c3e0e1e4b1c5154926dae21eed2df0918243dbe74493c2485a7ae89317390aca8344c521e08a4bc24c3004125216fd2a44824ccd3121f0705238791c3dce64890fbe826f4eb1208c10fa0824342e9a09450f18833d454c609830ab48b69412aa08711cd187b42eb1308011c228352c12960c9b2cc4df5c43b0169898600824a42dfa1dc70ecb8575c2ad2098318f08334c19ea0973056b87b5c190e0987058b8779c2e9a090d054e822743e820b1d04a2834c42c4227ecaa44d1c241a256489840083004157616bb06a585d2c12960c9b0bed9f5c43b0208c1042887d043c5a090d0fda85d328e1308010600825ec2af61d7b05bd8352c2e9608cb06658252c193617db0b55826ec4e6a7d710fbe87604137a08c10428827c43e821e2d0564824343f6a1e890ba682e7466861ee6a304c2494166620770fbe826f4f7e25c0929f889cd47612094aae04c344c2af6174b0f8d940243e0e0cd70b3985b4c2cbe16150af887712a01309290ee387c9c16ce08970ab4835242f4a0b9d0f06824343f717bf18494820d43caa16551f11855a2a7e308010f1482c141a26097b0abd875ec16f60d4b0ba58232c1996172b05cd8256c2fb616ab052d831542baa08e90bb4878b415921d75050085e228de30c01049485bf43ae65dd1066b82b5c3e0e0c870ee38219c16ce1d970aeb878dc12ce156918f08292c1a92090b0bd2876943ea615b904dc87d1413061f41064a858e415121e24a3b8c81dc3eba45510b4f82594d76262710f6f985c41a257d71865c8762415496d71abd8830029ae31dbd0eca85624194a0c9b06a5832ac2fd6171b04cd87e6cbb61617184bd855ec3af60b7b06a585d2c11960ccb0ad587fac3e36159b0b558296c71821dbd2ed8589c6124a0b33052a97ec41646171304bd8cd7c1a96094b0ad5859ac3ed615eb0fed89cd471820af90ede98742bf630c011d8e91ec4976257b18f08830443e8147b18f1485ea4b7633b090ad55aec63c7a2fa4a5d8c2fa43b7a1f7d0b1e878f4761266b0aed8c20043b2a15890aea832941536169b0ba58232c16961deb04b589cd415f21e19056487f443b0254a104e085fe4402566b184a5859ac3ed615eb064d87f6c4e6a0af9365887b7c3b2a5cb18ac483292d96316fd049282ccc14aa61d105918ec74f0620d130abd875ec2e9608cb069587fac2d5616eb3f18994c43e0e1ee7066b859cc3ce61f5306698c7842c96308304c18775c14460c870fa68325c2b2e249cb298c300416ce75510bd2833143d120b49056487d0411821608bf18c200418020b3904dc875e43e820cd9046082bd43b021fd104c48f78c3b5a20ad056485d542bea1ef10ffc85d34123e09e705a88db02f0630c01049485bf4bba20cd7056b87c1c190e1dc70ecb82c5c2ad273d10adc826e413061f410669833d41112171cb9e8dd5446b8e0c890b69833d42e395dd18b7e859cc3ce61f5306698c78461061dd704c18321c3c1a15b90b2b8348ac3a308010b89855ec3af6174b0465834ac3fd616ab0b75823e43ef20cd9059c87ae42e420a0105d087f442b421ead0f0c82b24179a17550b04825143ff20cc52468c247ceaa21f070f5382d5c19ae5b511cc082e5c3f2e575186438261c2ece166732a856d4618020a131d8e859cc3ce61f410fa98334c3c6a0b5104f183412eaa3086705b3995463e8a15a4a2a8c344c12f60d4b0ad5859ac16b61fdb1c60876f48b217e518f148797416ca09b304fd857ec1a9608cb0ad587aec11fa0cfd0ede85cf42f5162518f14855ccb7021ddd059e878f42e7a6791242887c4c2e5e2e2f347092e4290a36f91202882b94d1c25290a028c203c2e6e1fcf28c05be4617ee0ccf0b9f831fc4e5d679184fb85d3c127e17bf0fff89cba972352910efb85fdc119e0acf0f7787cfc14fe0bff05bf85b749a224990a2c8c5e5418623de30406876b29323092934b082c8c730217130ecb85e5c12f61f070b438352c158e17c70ad5922447182162905f48f302a5234b113848972442dba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x362cb7e2cf89471814fc5842d8296c2e960ccb0f3d82dec11c61712b5e2c7d74763a282106a58252c2e5615ab1c609f3143c5227350589855ec3af60b7b0ba58232c19961e7b0b5585bac14b608e315b187de42baa0cd9059c830542ed216150564992142cbe17890b699d124dae25484be62c245467c15cc585748cf82d98b0abb0b5d826ec2b760d4b0ba58332c2d9615ab0f3d82dec2cb638c10b8985754122a08e2b7a2c78a41a521dbd17c2823f418ba7b459a5e82c4ab68b2f85047e5ad163d9a75f90b3187d8c123e6d450b2e9532416256d4585bf93414ea8b1e2933c2834a43b7a56852ca2ccf84100248452d22833ac15d616eb06a585d2c1196094b0f8d8566c18b61d812a508804ab48b08010fbc823e450420d4b04a5859ac3ed60b5b0fed87604178254a10acd85d2c15560ac90ac497012908b09890fe8878642cd60d4b0655833ac13360ac9047c95e162d8a1714b3c2c200467c20c1524c28e3042b560bab06a58232c19560ceb04cd87d2c2e2a27350fbc823e42d8a54a105649a6162b421d80a4c2c78a42ed216150b2f82b74b7c216d336b895a1463226684ab42cf0844e6966858fbc823e416720cd914108352c2e5664852a4285ce416261d7b046585aace90b1789056455216a10a169eb242c2004140215a10fec82b2416d6174b05555421610020c0104a587dac19361d810f5c82304124a0ca50fa087a243c62090d05b08211c188e1f0706438799c18ce08c506125341612521da31cc08765c172e17970fcb8215c3e0e0c870b438261c3b0e1e470f538799c11ce0c47045385f1c154e0bd70b338561c63c233e1060a9601417d26c050ab4570168b221eb8b602c3514dae234230fa8832d43c0a1e850b7c560161802092906a29b5c4196a3e251c60875a42c2a15690b2f85954163209550f8c85b4c118a17b90b7c879c4144a27250b269f7e616c21f40aefcc259c51aa0828a6fccb614100175f9b38c85a643d3209990acc8766411aa0ad50f6a953e42e26097b06a5856acedf21df71e1b5dbe610025af9054085a0413ee6378ad7cd4be4141e0baf0eb78e492a5f30801267c8763c2bbe0d0104408d00299f34b79049f98de2a9f358f905d78577c167e5ae8ac7cd83e4116e0a0f0eb796ec4724960f9840095de43cee1d8f06808220476123400abbcdede413ee1df731bc5ede696f208cf2dd88e30296f363790ba787bfc8f616379a6bc82fdc199e173f0eff91ec29af347b90b72821dc14ee168f04c787ebc3bbe163f0fe796ba42e263c2104bd855ec3af60d4b0ba58232c3b7617db0b7582b6c15ca6c7904468344411ba5c790ed18d812b8f357d9363cc7f7c10020afd1771981e43b020ae105fa87de4660216b9063a8580ac0f308010af0829d42b82084d0ebe878b2ef730c010b08820444e3947b98f14855cccfb2179d0ebe825f4b57217dd067b8793c1a260afd04bd855ec1a96174b0af587f6c3b760bcb0ff585f6c7ece162d04168d00414a27ab9057c82fe42c8616030ffa96242f57308310ad656ae610021e292d7485c4c7162292118c8825ec2af61d7b06a585d2c11961fcb0af587f6c2ff61e0705e587c6c2fb608fb0b038572c684e47b10ab8875c416e21771059b8583c3d1e0b8f04a7878042e02080f0572855cc827215f30fc5914e4f27217613920514e63fc27939857e823e43ef215c30b0187b642c866ca8a09cc55cc16e60d0b0b4582e4c2dfa1f3337ec940e4109e1f9d157f930e42b060c5311378260c3e1e337f0fe19c50298730afd0b018354c3bea277b056c969043b5a0cf91690828c2a0732aff1cc0580e62c520a29058497f662c921f40b7ecc3004b7c2425934b055f661a226960b3ecd4f6497b247b1063b82bdcdbb14bd98f478253cdbb153d98f14855cc3bba0bdd103b82df2dbb308010f149c2a48f62080f0572820043c5215710eb882dc42ee21f71059b8583c171e1e010b808203c3e66635904278344413ba44d9296c9cb6616466960a96cc5c4c5f0a0b7d0ade8a78c44ee0d0b05c98abfc73022dfea26cc75cc167a167d34b082c8c7302171314f18765c2f2e097b0ac587c1c2d0e0d4b066b82f5c3c0e31e1048587e2c3ea61ed3053958d66111a5c593b2c891149cb217131c58825ec2af61d7b06a585d2c11961fcb0fed82bec3c0e1f1b063d823ec15b66298a72cca60c15f976598ad1830042e262f8505be856f444ee0b93066e8ec745bfe42598b08820443e815c59859185c4c7162292117c2825ec2af61d7b06a585d2c11961fcb0fed829ec15f617fb0f0382f2c3e3617db049d831ec11f60adb0f6e98a6416fa09bd0ade9c04444ee0d0b05c99d66410ea0becbaccdda642b22337f12ff87cd42faa0945200087c1c158e0cd70514829cc3c921ed306528323aed330afd1137858b42c060d53045689dec3f1a0a790f928aabac5330afd059e859f43c7a29e30fc59e26413867099344c828c2f133589104e687632d13308330b9c9c302e1330afd305489674139a160338608213414f21e4304e28254ace3308010f149894498525ba90f40826042ae21d7105b885dc43d5209a90ad482cdc2c1e1e8f05c78253c2e9e0ccf0f0085c0416520ca93fd49ffa49dd20b230b898be143af66bb1046582d742d5609650eb987b242cba681138b48e604167a1d970bcb8a78cd7d21f070b438562c191e0cd705eb82ccc63c2090b0fa9829caffd31fa50fb28323cd7d20b3d2b7485e7418ba165d3d748213ad7d3207712228f1142e2638b114f1825ec3af615bd05ca8352c119608fd065287c943f960b5b0fed85aac2cba1dd30b9c82b24101a1de1252053ba612ca76e9ad749aba2add31ec9067e91ba67b0a16aabd74c81dce2d15ae992228f112d5d3171314908be146322097b0abd875ec16f66bb106a585d2c11960ccb05ae87f2c2bd60b5b0fed82bec3c0e0b6b0ff587c6c11f616ab052d82b243d92165d34089c5a4167a0a7d14f182bf43bc24169057c828c4415a1dad040687bf44b3a1dc30b2985d5416f21dc50ffc87f62e2d3) (ReplayFast.packedGroup 6 0x1f15047285b7418b26664b706c791c1a8e1f070b4385c1c3b8e1ec70af382b945ba94a0d8400878a415fa1573064082c441a6e0cb7063b825dc15ee09f70efb82fdc2c020b010b9482aa42be62ffb06858580c2b061ed904218590c2bb20a430f5b889dc3b6e093d0f8a85824f5ea1737062c87c2411ca65f5042682ddc13ba6664b2fac5bf42f3a16d30f128abfc3cce096704c187c1c190e09332f7ac575c15ae3bb2a77ac33b41a22162904b88f43c3d8d7af5856485c942f116af58400878a42ae60cf305b982e2c2f1608550fca82e543efa08fd38ba93dd4b8ea70f4ac7ac79c43e9a210516d25c3d615fa0af939ba8580c3b8616b9203a9edd29eeb08010f14875c416e20ac904075edd63c5217a921da87da4e90973758400878a415fa1efd0b218290c3d721eb30b8082e842b4217a91980834f43ed20ac904ae5c5d610021e29057e87d24d4ea16030f5c8590c14860b010b8082e8466021eb332da5a9d610021e29057e87bf43b8616b9323a971d63e220c913054531d6145230f1052487d02c8eb1e29057c901d4876a0b29275a87b343e5a53b50b56501d610021e290fce829742f1a16530fe08760416ea1d710bb885f3471221dc50fec54ed63b9a75f8b1dac3444109d43b58400878a43b0217a904ec834f416a66eb4b2dac5ea41a7a095cbcdac200415fa097b0ebd8352c11961dbb0b758580c2cb208f8b75ac7acc12b94eb58f76822f2ed6b0b270f53834e41a0946b58494820a4158e16c70f838321c3b8e0c27106250ad610020afd0ab98580c3cc61dd90b2185764148617130ec082dec19720ba106658cc0414b615d5054582c5460ba1ff110878ecf412b947358ab98316c3af615d5064585c4ae66b16eb047c54cd61a9617fab19ac2d8c167a171317fb8c95ada6b1e49349a534d6109a1fc105ba554d610020d2b0f8d9d392f26b0ad9050a85712d26b08b50fea922443b8e0bc70be387c1c190e1687066b85d9c14ce663585998769414e616d30fa25a8d618460982a51ac586411f97235b0ca9a584164665551cc082dfc3dda4834a61ac33ac3f36167b04bd823e42baa17130afc8238a906b6355056385b1c3e0e0c870b838211c3b8e092704338575c12ce7f5506a58252c2e5615ab064d9b752a7ab15950b4f58f563ae672953592879547c056dd58f149e7541a521dbd3da25975614aa7294a2eac7654194979d58400824a471821d690ab483124b4aa72950f6f91c942b2a169f2e6a82a943ef20b890575827ac14020bf50ba585b2c12b61edb05ba8cc02b9ab08010600875cc16720cb90ec0823043e821f31054c82d843f7a0a9d048587d4c60e57f55867585c6c2cf6097b047c85c4c19b208e3056c857e42cbe57e52b9285b4c79c163558600824a42c520a290b8483424189216491f0059556180209290ecb85e5c10ae1f070b438761c158e17c70ac3858a414520c490b249ce542ad166558bba8b7528cab1f89045882a62b4ab099504aa859542d3e1edf0b9c8229284ab0c01049485bf4b7c24ee50b14828a42e120d090fa087e24abc9685586008c0a4125170558b7e82b1c2b8e1f070ec38765c2bae09d718f0879cc6bb20d3304c15ee562c520a290b249e654e72b1e090fa054e5612521e4706a387c1c2d0e1dc70f639d656572a1568aacac792416663c98a2cac2b4c130579958600824a4189216490ab49a4543e8161958f6687cb4ebf21f63048f952542e7a6961059198d94132a6fc50eca87b7ce52b1e49059995c9414520ac70f838219c16ce1f450ed2552563c5265150694876f466be1f7d055d85aec3d760d4b0ba58232c12961f6b05b587c6c2dd66a1504009d454c6ca17550bca876543dbe1f790f5c82804814a1dc50f788bedaea2b15a32bec82dfaca2b7915396c98d92f22b09950baa9f852d22b1dc70fe38a98c3e0e1d870b7a8dc3afc2b4a150b5d826ec2e960ccb0f8d82decafca162927729a85616460b12a50ac7df4137a6961059183514484215ab1c60875a47f42174b0f8d95f942c520ac70f6387c1c2d0e1d970aeb82b9c730231e1065a9ef942d2a4000abf2c7bc43e121dc50b2f5ef9612520a13063e82b1c3d8e1f070b438771c1a8e09170ab482bb41a621e70aaf2c55a43b8e17c70fe387c1c2d0e1d87066b85e5c3fae41e598f0825cc19a61f53397253b962dfa0ac70ae38d53c3e0e1d87066987d4c3b2e72e5b3f08260aa5cb1e290fbe82064194a1edf2b929639299cb1ea10ec05d3962b8a54e58ee282f04101144e586a58252af1cb0a870fa0563963c521d73040c832943dbe1e490599828a4158e30730f8387d4c10ce0b670aeb8242c3e8a1e550ed252d9615c22ae2b9b2c20043f821fd8b1b2c7cb4ebf21f63048f83374a2c94d658494858a4158e16c70f838321c3b8e0c270ab487d443bd151659e10878a4a94a0d290ede83164d0ca0cc53e325599619b266658f8485b4c3c4a1e6704b387c1c190e17070b638ac542c517c6591f0857542e2a20610acd5d19615d616eb0ba58232c2b360c5b36a05a1962cbe6065060a8c644974960658aea8216c2cb6174b0b65834ac3e3615bb0ae2877143efa09d90f1e82022974b0801335282dfcab4a1d8104ec823e415820bc5103087c6aab4b17210fe882004180272a50fbc85d8411421e1906a288a8412d6398104658ec742d362b8f0fa059a9610022ee304ec8760415c21f793952c2ce43e720cb90b4f87b7c3c8a1e49059982954c94954a5bc529bf12c94b17a51d1e9d542f14b33e1062c858542cbe24210b958326cde4940a58400876043fb24df8b792c33748e4a77258f6f95c963e1216d3359251c96114a0ca5065c82e22d64b1e4905999cb02e64b6b45057f9bd14d98a742505bf97894718215ab05d58352c11960ceb0fcd859ec12f61f4b0aea85c4c11c615f915b1578961aba7cc5048f93f142baa0c150b0a8597c2da66bc51cc08765c55fe1f07065e8792c3dc6083704c553096ec921568ba12c20043c52165d067e9bf1415d215d50fcd8316c1a9608cb04a585aac7fc2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59bd840082bf42f1e0c4f28dec91948d7a282106a58252c16261d7b046585bac15b6495ca35ed22f4d63a4abd05895aaf6f15a15aaa55ec25ec3af60d4b04658252c2dd60adb352e5b2f610020afd345e952f62d6a1eb5065f8cc04b17b2191056d5a2f648ca60bca45ec55cc16e608f32e9e582f61802157305588351419a208110b0887d042e0e15870f838761c3d4e1e67042b93b7416e608f32dee974f6b87a171304bd855ec3af60d4b0ba58232c129615ab0fb58246c173609db0fed878ec3b760afb0bfd834ac18d60b6b049d85bac15b6173b0afd8e49411f21f79215a85d54aa995c3d857e855cc3cc60c8b04458580c3b760bbb0bdd821ec1a96174b046585b2c10d60ceb0fcd85e6c17560acb047c87de4724a7bddb62685752b7bb0ac3058992f7610020afd0b7e825ec3af60d4b04658252c2dd60adb047c87de419b21dc30b5c8760413b21fc1198085e7c3afe1f1504c185b8c1a094edd840082bf4b6ba0b1304bd875ec16f60d4b04658332c129609db0b7582b6c14b60ccd047c87de46e2e0cd93bae9ac743b8616b90ec0827643f8233010bcf87c243e2a08e50b6987892eebb08012baec77643b021ea130545ed76a66a15f2adaec7a6413320ad53f2e9ac74faba0b12a1aec5d2c15d57d5d840082bf412f61d7b06a58232c129615ab0b7582b6c7e82495d977187de43b8616b938b68cc02fcbb725d04bd875ec1a9608cb04a5856ac2dd60adb1fa09a9765dc6651d0fbc5c97610021e29057e855cc2e2608430bc187e0c11f20ceb0575827ac1a96174b0b658252c2b561ecb05e5834ac3e361edb0bd48fd0412a215e519808571417ea0c0914a65ae7618021e29049485bf42ae60bdd0bee8353c2ede09bf0f7f87dcc8c3a24651d6082b942d320ad506a283344923a17610408858443e82170705438561cb7c21f070b438761c158e0b270f538335c106e17c705eb8215c63c27d1d05618780c3f860a7305c985b4c10be0d39358e8576411f20aeb0b7585d2c11961f1b0ebd87f142e261ef10b31956b410516b1d857e8580cf36a1dbb0b898352cb3597d1d8b7e8260c4ede16e306a185a546005651d840082bf43bb21643126287602923b63550f6385a1c1a8e087104e8978764e5a0b12b70ec24a41a620d550ab482a541969461d8bba9a874b43b24651d605a8762dfa169906a2833441a220ced12288791c128e0d470f838321c2d0e17070ee38765c134e1ec70af382334169a66550411830d496da0982a7f6c78a42ae66bed0eee82f74137e246505be5afb6a6da6deca5f6d3444d2c253ed9cc085e5ccaaa16870be392242dbdb15732b7682dcc11e64eed36769e7b63c521573044582a2c2e260b7b141e8332c14b609bb251a857529ddb1e993b76ca0f4162556edba7688674484242ecbd76c351418b20cd10676891442e5a218304a350bb62ff66ced30b696d12d9db305d0589533b6168a4724ba76c78a42ae61ee504f28263c3f5e1f290fef85dd4ceda15d5042d8596c2e9616cb045d856ec117a0cfcb3b6c5a641a8a0d112db6c33b4dc1a2450a5b6c5b8c2e860d04a9b6d71b44842080104a5945b416261d7b046585bac15b62ee30fbc965b6109a1f8d05d09c5b63f821d80a8b6d2d941001616d8f14855cc2be62d350bc5973129cdb15732d368352c12f667ad3d36c222c2e255a6d8bfd878a42ae60cfd047e90eb42be64bad1516571b610020afd0ab985ad43d6a15df0afe8763411b60cdb056d8352c2e9608cb0ad5879ec3d761d7b1c9285c4c7d060cfcb3d6c2bf42cf6097b04fd8e0f42e254bad8b0c85c2c8e6a27850ed950eb62ae61d8b058988d142b654dad8b08821c2eb5b08a32396556b6cd5a0d04b2d6ce6043e9945ad844f87914183d59ad8b3d8238ad35b30e11cc0526b63eda0cd10b38546b62cca0c650f4f506b62dfa1d73050987a4c13260d032b56c5e8c2ce566ad854a8fec28d5b0c0105148308410516aad8624820a2955b08a70fd3821e42f0962ad86009344484aa39810ecb8215c3e0e1d8705638561c771178ad86a5833aab15b08010ad5876ac17560d4b0ba58232c19561f2b0bcd87d2c5c3e1d8105e09ebd28e5b0afd1e92855cab65b09c92374823f2965b0c2b06a587f6c3d59632d8400878a415fa157304bd855ec3af60b7b06a585d2c11960ccb04a585cac2b561f6b0af58246c173609db0fed876ec2ff60d2b063582dac3e36095b045d823ec2d5616eb056d85cec2bf609bb047c87de475821659066c82ce4d5ea4a0d226693dd4d89a66cd0f8985fdc159e1eef0f9f829fc17fe1fff05fe85dcc2e5e6ecd069485e543b2a16190ff48c354117a169f0f5c87b7c11fa0ac90f66825142e420a010fb285e742cba160905bf8331415b20b3324685bb363c5217a9170f87da4f5e966cd8400878a415fa15730af98a8b43e7a093d0b0c87fa411fa454d056482f04e99b16090ec08576468c944cd8f1487d24f91a179d3826955343d1e094f0ba78333c19522ffb3cda87b642bb20d0f0f87823943e2a1f09062c835142da61e250f338259c3e0e0c870aeb8339c6bc1554db626829f48a9b08010f1482bf42ae615f314b28a8b43e7a170b059e824f42f2a1d95060c833342e8a5535392687bf43d720ba10f565c93615fa160339b28770c2b86178d375a5b13610021e290fbe858642f522e1f0ec082f042b8216e8a426df6341001704d857e855cc3e260893064985a4c2fee08cf056787bbc3e7e0a7f05ff87ffc13fa0bfd0bb98b8bcab1a4d8d05bf5f6362b6209b10ae0933929b1b0c5906889c8d2ab1b1e290fce95f94fd1a0d290bca876542c3234bd0f5c9f2843ef97e8d9c60875a4dd1b0c01049483164e46a08110b0887d042e0e0a870f8385a1c158e17c71fd8820a2f91b08010f1482bf42ae608fd067e858645ff67d0d0f898224c192616930bfb8233c159e1eef0f9f829fc17fe1fff04fe85dcc7182173d069e8b8bc3dba0c59391a834449a6a0b7ebe86c2bf4545a1571059b8583c171e79b50f6c8590c2bb20d0f042687c3c109e) (ReplayFast.packedGroup 6 0x929063e87c343d3a1d9d0b8c821f28d27173124d65ea4e1392362d040c85ea295270a451bba9de8aa5270c0d3149c5dd41a994293a65182c4af927425906005724e912257e2b649c30343e994c938b7e8765c2bae31e1270987b5c130e1de7046687d343eea3142b049c5bf4d62608b524488771c2f8e1fc70f8385a1c3b0e0cd70bcb9b78ad627781318f092f8cbfc616fd05638335cafc609730be387f1c15a608d30b438761c2f2e72e4b489c2a1c67d24be2b889cc784ec25511384b98b674912141138514858a418921649342a5384e9bc616fcbb09c75cc3ce609730b198234c12155a13b2aa8ec7488260ac70ae38d53c3e0e1d870aeb8275c63c274138f39858cc1266301ca209dee54180178138aeb82f5c3fae1f070b438761c158e0a870fe395f8abfc71f070ee38765c8bc657e38600824a4145216290584824244c694be38b7e85c1c2b0e1f070ec38335c10ae6de3b631825ca9bc71e7304b9824cc8b2965e3b01c830028bc715c70ec39f18ab3c71dbb0bdd8352c11960abb05d58917283c71f4f04478f58c158e15c70f838761c3b2e7c62a371df20c19fd7ae38400878a415fa1e8104c0875c416e216030f648da743b756ce38eb9822d43faa489105e387f1c190e1d87049b87f5c594570e38bb18acb2a1c709dd0b9b5838e13ba080ea071c79c412e20d310f188c1e29ec71e63042985a2aaec7157305b982d8c54ba1712adb1c7b7415ba162ea5b1c33743eba162ea9b1c75cc16ce15d710ec87692bac730e105eb5b58e1802092906a082d0411e20cf10578829a42cd21f4f0b6787e0416ba096506079e18c18b20829056385b1c2b8e1f0706438761c3b2e172704b39d18cff46088f3e31c5bf46a9e6c63846982b4ce5c9746393a085994111e44638b6985892f0c70c59041485b1c190e09670b328223c3e2a56a2bfd1c2194f7455fa38668831649de94fa39210969b2ef472465047e9da8c875a269cbdd1dc154151d5ba3848e85dd42c9d4ba3868b82c5c3e0e0c870aeb82b5cbb4731e136d1c79cc12e60cd32f515568e3c521573067487f349d4559a38ab982dccf3d949a3867e823f4127a0d3d20d1c90845a697ea38f838799abd4716fd2d248a50a9d47088b045e5da8e9cda0cfcab51c5b4c144966a38b06824c47b017aa38fd7829bc2ade176f36518f1142f7608cb3d9182eac72496ca390ce8d2ba99470801057e825ec3af60d4b04658252c3b7616eb056d945b43ef24abd0b0185ae43b861d81053a8cc02ae472caf0b8959c8e2e262ff705165ec8e788a1dbb06a582aec7b3573238598879c2a6471ecd0bae9d70c164615a304d185a8c11465e23062c9188a8a471dc70be387f1c3e0e16870ec38335c2f2e1fd739e15f88ebb867dc2af11c5bf415061f4f049f85efc3dfe7c82a311d088c1802092906a0823c419e20ae52772820a284475023361182b94dfb16c23857e829bc2c061dbb06a5834ec1576095d1c615a08e2f520a8b0b0c85752a0470afd0f4c82664f78647c30fd7829bc2ede1603119a8e4928f8771c33ee15ef0e15fa0cbf1fa088cd42c0573c38b7e82b9483c963c3851385a1c2e2d7dc3857290952bb870c01057296f8484b175c3a7f69ae748c06177539819db0c2f1e0a6f3c215c70e15ca4d10a8e1c788c130561c386848f88283870a9506849bb0abd870a7d0b565bb0e157a1de8a761c29f466bd76c39f4e83004125244c306a0823c419e21f4f068882b9418520ac704e387c1c130e1d970ef3833b4730208cca261c9084918578c38eb98575c3c6e2ca2a461c30042dfa094b0fe5856ac3ed6091b04ed87f6c3b7617fb06669d10c16b217590fac833bc3c5209290ab98351418b20cd1068889144d5061e4704a38351c5ec2158b0f838321c2d0e0be905aa857cc2f4e09a70f6385ea4162a160506028598c186a1713051482dec10920d190665876bc2b0a0a5b0b57856542ba97443a341891945a2a584324215e10e1a227a82ac21cf40c546d6843a39a9820a9087157338c182dcc917a4d830fbe8222c151617130abd875ec16f6174b04658332c16d616eb056d85cec2bf60a5b047c87de48a9a15d4a6c1c864415fa16eb0fbc85ae43b8608b904d6876f4146171838ab99060c2be561838baa98cb283071e290589856f43efa44831a5e82ba4132a632ca341c5d84f5070d45062c96db2d5071d7306a289144ae061e470f7192c0af90716fd0eb987e8c10c60c6305318240c475944838f1482dec697a0ccb052d826ece40615d4b041c78a418b60cbb0f5d857543efa0ae9045e55c0e3ae60d4512289ebb43c8e0cbd2581c7c1c694d73038f1482bf42ae61ee50af28263c3f5e15df0f94823ccceda37170fcd8216c9f8a0d4b0ba5876ece452178306a28316419a2553504cf87c2411ca4ef4a301db6f4b2fa577d290182c4a940716d318395c80e15d21f7ca901c20041802097b0abd875ec1a96174b04658252c12361dbb0bfd87c6c18f616eb0b9d857eca2da1fdf0f378313c1a8a0c590668923f4b3fa0cd90b60876042e421f2122fe87d042e121ef5059082e1c2f0e1f0706438771c128e3efca2fec5c1c54060a86acfec200415fa0b7926fc8760415821ec1357e93df42c060ab90ba287d7c4ef617650bcf87c242c516afd857e855cc2be66cfd227e8580cc6aa0ab9327e5b3f612ba1eb331aa8574cc9fb17650faf513f612ba1f9331aa823942f3d48fd856387b1c3e0e16870ee38351c10e209d11f7e53df63cc62d2d0f2155df610020afd0f5a826d42f1e0a6f05728351418b20cd131aa87b1c2d0e0d470438827441626097b06a587f6c1359597d840082bf4a97a24650589825ec3af60b7b06a58232c1996094b0ad58276c2dd60adb052d8333411f21f79263e87a6413323f413eae92af4f3694c7d84008dc5cf0fa48bd2bae9e6d2f0fb0801057e82b0c3b8616b9055c822e43b0209d90fe08cc048b5a1e6f0faf85e7c18b20cd10bb287c242c520ac70b6387c1c190e1d9704d392f72db7b0801057e85d84b37a6cbd0537946f43cdd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bf12ca985692d4d709293cd587d7c157e17770627875fc16665c4b2d249efc43e7a24650fbe826f4d35609290b7e859cc3ce60cd30f1a87cd4116a31e104c18a98c4c7a1dd70ab48321c1a927649064b8248c173953ab8ab98e454157616bb06a585d2c123617fb0f8d85d14624e15f2bcd5c7bb4b95559abaf559a6ae19ae1f070ee38219c16ce15690fa28ba72bd5709290b7e859cc3ce60cd318f08260c54c61dd70f06855a4190e174d06a48325c183a1d9cae55d712c1a161f3d15da83004125224650fbe826f4de56732b067885bc43e9e0a8f05999acac2b396f2b860085bf43b6a17b50fdf85d7c16661e9d3595c225c92a60c96b995c30041252402b054885a442bee17810fdb969249746740b05999b8ac3e0e1e47066b879cc3e6a08b50b38833b4bc573d9b047b5b8ae2dfa1d73063e8219c16ce15d70f1b87d14121631e10f2a879cc149675510ed282b5c2c460c8704c187d1c3d2e0cd3067a85a24163a171d064e87af419da0d4ca015c24a42dfa5ccb048185b7c16667ecb36b898f2c3e0e1dc7043382d9c2ad21f4521c558f2e164e1ea70f738335c3ce61e350f9a9472c2eea0af5067f834e47402377516528f112a39708cd0676988a419fd7ecb849485c1c110e0a870f4387c1c190e168704c38335c2ece17c70b33879cc2ad21f45041a8ba72b9975a493a058ec74d69668cb0f838335c2ce66d713aa55a32e12521d730ee38219c16ce15d70ab487d1412163a8305aa82bd45d3a474bb6b88233419da634ab5a5c2cccbd46734bb6b88ec04c6976229046f50d2e2ce60cd70f838575c63c278c2baa5c5bf419a65ea304c187834cfc2174d0ec383074152e1e9cb0a5c24a42dfa0b332378940243e0e0cd70b39879cc19a631e115318260c3bae15690f068321c1a920c9705ce5712e2ae615f30bfd8201c1a9608cb067585c6c3f361f7b0fa58346c2baa27350ba293dcc3b8a15d90b2953e2e2be216150ee282b24164a15d4bdc5dba2c3c495b8b8b398335c97171f070ee382d9c2ad2438b8b2a8ba72fb170c01049485bf43b6a17b50ebb87e3c173e175f0b6982ccc2ce60cd728c5c7c1c3b8e08970ab4835243b396e8b854487d029d170ce318015da2e2dfa0c830541857dcd9157a8b84948771c124e0a990ab45ca2e12521dc705b3855a42caa17a4ae45c58d43c496c8b8fa791b8a99176b0b0f5d826ec11960ccb0b55858ac2b920b690ad85c22e2df20a04a845d022c1001608b96c18200281171d810fec856843af16f0b8b9e8ce2a9e1715730af98594c172a470b8ba287712f6171e5d1be093e8ad6171e29067e8d8b419d216ab0ad88232c14555d0b86a99b42e2ae615bd0af982c542d1615d50b749fecced65690b8400878a42ae61f690af885da413e243a90fbe857543b02178b170f857cc3af2168b0bb187f629417080f04b293dd2a41715730ade857cc19160d12ae05dbdcc13923b5505155d02e3dce1de70f838261c2bae1ed72ed15a02e763a6d70a405c20043c5215730baa82a2c2be608bd05de90d4c2fd26273056459fcefb2609a30b518228c2b460b7f05bb87f7c197e1d7f0f37825fc107e166f04278f1143b760bbb0bdd87eec10f60d4b0ba58232c199616cb0ee5830ac12560cab0435875ac19d617eb0b8d8266c3f361f3b055d825ec3ef60a07041587cac3cd60a1b054d85e6c2eb6083b0b7d8241c17d615db040382c6c1596577325c9858babee70ae304c55bdce16da09b0a7b9c75e47a6a09c4abb9c200412ca5173067287d942f3e1f5f32b99b64c2be216150564857543b124d73bd7a8760413b21d78b2b9c56243b2a0ac90aea82b1417e22b190f92545ce10021e290ab98ec7498e66d9339998c354143217e9060c82b242baa096d0fbe82a2c117a6273b63985b1417e24ce50ebc5b1ce46c61714a639c78a41a5273b323d9961cce5665cb2ac39c20042ae615d5365985e2c2be645b33fd9c2004159216e90b5087604f5ea15c10ebc51ece3c521f6905748572414fa6cb2b9d9d8accfb660a7d3a598d8b2fb6708010ab99cacc2baa178b0af9906cc8b6709f10af890ea43b02168b170f85d8c3fb21d78a0d9c57242dd21e7d151b8cf6ced6708010bb182d8c19f21e510666897f4140221c2b959c55cca5670b1512ae58ace3c526cb30574972ce12da1f7cb659c575412da64b2ba59c78a42afa3a2cb259c30043c5215731c8a87df42c7a1f690f9e82b242be6165325d182e542f1217450b90877143e82179f0510830842da6171cb999c20043c52157336c982fa461aa5be139e9908cc132a1755042a876543fd215f30faf82b2413920b332319958cc546e1f7d059e8be84cda556338b09855f42d15463385c98354c3d8a16730ebc8335c16721f073298508ce10020c010ab9857543c320c150f44826242b121d810faf820cc11820b330fa087e2c3f4215f3068a87854183e0cf90bcf83514150a16d3044f8ce7414aa363cb9e9c30043c52157304de8586410320bbd0aea82b242be60bd30f0a85e7c168a16090b699175411821f5f0fa082ccc2f4208612769c59cc173a3343066b59b4e18021e29049485bf42ae61f7d0b1e92e8cb49243530baa821542f2a1fe90af982be415920d0b044582cf43de21ff90f3f83334183e1ead0668820342e421f41051085c7419a60983153199f842ad22da50ec382a543c4e1de8a1a9c55cc2baa1e1905458562454e57553840082b242baa16a105ca85e22b2a70b670bb39254e3e0e0c87066b8775c442141538f969d7e2fca715ab06a5830ac3e760abb04bd856c419fa55a306895694e9cb21dbb05dd85eecb3c60d4b0ba58232c19561e5b046d82aec3e560bab0403833f4f72608010f1491e4c1a52173d0fb48d8b42d920a650bc4828043b420b7505c651e4e6c8a1e28bdc9c78a42ae63915191a52e4e15ca77b8b9c9c26fc12fe3ac11fc293962fb271e9904cc9b64e2d4608a30ad182dfc16ee166f04279ef0ab32751930ad185dfa9327176d29495c64e181a0d4ca8c9c59cc19ae1f070b839b5c2bd27) (ReplayFast.packedGroup 6 0x1ee70b0b85f1c2fce0d4d0ab485dd42f7a0b310566829b2ff8f1f533aa557f1ea08e3d9b0b519331aef8f5ac70eb955f1e2dfa1d730f498264c2ce55bc78f149ed1c2e7a1f7d28238f1142d4608a30edd82eec2f760d4b0ba58232c3b960cab0435833ac3f361f7b05039ee1c10561f2b050d85d6c10760beb0aed8201c2ed216152e8556b1e3dce1de70f838261c2bae1ed718f0879cc12e616331f015331e10021e291e228228c3b760bbb0bdd87eec1a96174b04658332c3b960cab0435875ac19d6171b0fcd87dec140e4146bda3c20043c52484706a58772c1956086b0eb5833ac2e361f9b0fbd8281c50423c450b518228c177617bb0fdd85d2c11960ccb20a3c20ac3e560a1b0bcd85d6c10760beb0aed8201c16360ccd348582b243b121d8132239d11c2eaa0ae9058a9b42cc10574478aea85654438564478b298354c162a09d927b985752908f1dbb1e229411e162660478400875ec119616eb0fbc8ad8c15720cb93cda877643b017b878ab987e6c2baa178b15cd82d8c708963878494875cc16ba63fb39fd82594676a273535fd9641cfbf617e50ff2859dc2b1e086f0bef8357c1666770736b89721c3dce4c870f83832ac3d560b6706a58332c2b4a1dbb0f7582ce4788a1f78ae43d84ecc4520a3ea643c7b9c3bce1f0704c382d9c3dae1da50b3987a242da60ac90af88567a810f1dbb1e2282c4cde0f0b7b31968e782ee0f1707044387c1c190e0cd70bb3859cc3b4a0b930b6987a242b3e15f10b0a82b2419560aab06a585d2c12361f1b23855641e125216fd0eb987f74107a0c3d051e87bdc169e1f6f05df827fc2ffe0c6905f982b7c1666780736b885c1c110e15870f838321c3b0e0cd7064b8215c2ce61e9d06698c50af00f62292c03c284c11fe0ced309d85dd43dce09e70f838321c3b8e0817058b85d5c1a5a092d12518c5742bc56bfb8abf820fcfbf573fb8bd782dbcfbf563fb8f9f82ffcfbf71573391d833cc2b160b73205d999ec12ca24651c8a878a4676a2735387d87df43ed20ae90b9e9ebec1a9662fabb7dc3004125208f10b7896e8af5f71dbb1e2282c4c95f7448304ca98cb4890562fb8400832ac3f36097b056482c4c788a0bbb0ba587cac107617893aa9876843b5970fb8400878a42ae6178b3abd8352c19561d6b067587e6c12f615d5058985da42c2a09151e2285a8c15920bbb284585d2c14021f2b0bc45d5ee10021e290b95876ec788a0b130ebd82dec11960ccb0b5585bac14b61f790aea85da4159215a10bc4599ee10020929057e829642cb21e5904ac83564156e1e0f0637823bc2dde1f010efe87ff42b5e166f1d8e82ccc7e466d7104b298eece8167bf12f55984ec19ae096f30d487c1c2e7a156916d282d9c3efa0d493b24826f498b563bb8eb982aec2d761ebb0add8352c2e9608cb0b6587f2c2e560c1b05ad87f6c3e3608fb0b558596c2f12080d2c5d87b2467660bc53a059efc4bd561eaf066b85b5c2da61f070b438ce742bae0ae704858c784192a0cb504a282abc3f2a3220ac5dc78a42ae617690aea87e542f164a40a05dc200415fa1e5d05b292cec2cb21e5904d182de4875a16eb1ec2823f296771e290ab9954ec11fa0cfd27d185e2c15d237c11f2285752aa770abb04dd8352c19961dbb05bd904ea927709a315da92a4aa27708ed3649584ee19da368ca09dcdf0416257e3b867685dd419a208cd13208a8d43dcd663b8ab98797416ca0cfd3d8587cf45a49723b849482bf43ae61f33322d96b6c2fee0acf0f77829fc3ffe0bfd05bf87b7c763a6d7105998fc8ce8165eab3df88335c2dae1f070b438771c10ce0b670aeb82b9c2ad22da518f09d9241a924c5b0ed2826f43f7a1f45048583254196a0d45048f9876c3efa173d057f833b4618561db855d826ec1a960ccb05ad8276c3fb60b7b30458344c3ec60cccad6dd4b6c11de6f5aa56dc771c16ce4c24a96dc30042dfa5a49246d829642eb208d90b5b8243c3b5e0b3332b5826bc3cca405aa46dd836c81b60ab737ad5836e18de6f5aa06dcec74e8164f5b37adc259480b54f5b8400878a412520afd0ab9875cc2cb209590f07856bc2cde0b3336b897aacf7e20cd70b6b87c1c2d0e1dc7043382d9c2bae0ae70ab48b69463c20d493b24876943e8a4c5b04de87ef412160d0b064a857cc196a17fb06a28352c115e17eb055d824543bf20ce90fbe5316ec296500904c29ea2ac8b709290b7e875cc3d2609930ec987fdc2d9e5b8b04ef5016e18020929063e9a5ac96d67d8b3ccd823c42de21f4f06278223c151e4ba30b6982ccc163a0d1d0b398ae6c2eea0ad706858321c3d2e1ebcbccdc30041252246515cd8342c3e7a1f7d04de9e26c2bee1d7f052f85b7c2da60b330b398335c3dae1f0704c385c1c3b8e0b670ef39b5c42ad251cb06a49d92415ea4ed306b087d02f1373b1d2d249d02c97466f1b3b8d82cccbd461f5f0fdb9cd2ade370bb72e6585e7aee3709290eb985b4c2ce60cd7056b85b5c3e0e0c870b438771c3e4e17a705b38225c3eae15d704b38205c1a8e090b208d87d7c3f6e474b0ab482bd47505411b8600824a4ebd61e55054885a443d220991042085ddc869657eb3c0d9106cb8361e0d2f15833b4c5255c1b8b7e8284c13060c13067a823b4e325441b84a285612f03716fd0b1187a9413061fb9067a82514bc560ced0596859c43e861635061255fae2dfa17a50ace8588c13061fb9067a82514bc560ced069682cb42ce2081d0fa19722aebd709293df8967ac2f3e6d712cd5567ae180209290b7e875cc2da61673066b82b5c3e0e0c870ee38249c3e4e0b670aeb8259c18ae0c370ab48c7841a9276493fb593b4c1ac209230fa08260c3f7209f50544858e42e3a0cc30f1287a2c2c6a434b04c282a62fed71d7304de87ef43efa090b0b1e8a8b4192a098b06a58598c70894b6b860085bf42eb208d90b5b8243c19de09af0ed782ccccad5556b92328e452cad77bf10b698569491821672b4b5c30042dfa0cc50af885854a7566a6b0bac823642d6e090f0677876bc1666))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x893064985a4c2fee0acf0f7787cfc14fe0bff0fff827f417fa177305bf835743b460ba31cc08765c172e17970fcb8215c12ca1f07064385a1c130e1d8705938799c11ce1ee7066b8311c114e17670be382f5c2cce15870ab48b69463c26d7134bb823143dbe4d0f057f93b242cbe0ce50b698abfc192a0a25061282a243e8209390b1882524121a0d4505b0832d412aa17b8a687c33b42eea0b4d262b83034126a094529ea9cc92921f49770f37855fc2eee0c4f0ebf820fc2cde177f244b9283c3cfe09652b3b5e83e12aa0b550409859b2941f092904b2955ac676a27351bba82d7448ca0c1f06a283344bf8e1f5f0fb282cccdeee7af70ab4835242caa73f70f838219c16ce15d70ed28c7843e8a66350f8a85b5c196a168705735cfde2dfa0a130f538795c19ae45f70539878d44c7a76490611915da8bef16fd0eb98284c1a861f530bd18308c104676490bb387d9c190e1d870eeb82a5c12161fbd05ce5ebde2dfa1d7305098771c178e17c70fe387c1c190e16870ec38795c19ae1767053387f5c63c20a730b698350c3ea61f450bd18242c18461e550ad25bdde2dfa0a13045a87f545b4a1dc705e385f1c3e0e0c870b438795c19ae17670533829cc2da60d430fa285e8c184615a4a2bbc5e8c2e86094306825a5de3eca4996a4bbc200415fa6e770b2c879646322096505bc5b9de912e0b5d04b2999daacef2465346b599de3b460ba3313b5e9de18020d4504b8879c416a216310fa0589deaad633b5139a891946eea68d7305b961dc11fe08f70b279b35ab0ef09290b7e875cc19da73b725db87f74147a1f6f05df827fc2ffe161f04c185dd419a21d971d1a834b2976f76b7269b5cede180209290b7e83504168208f1067885bc43e9e16cf04c185dd43b2e0b970f838321c1a2e0c973b7d82c742c7a0bb30fbe826f42b3976b78600824a42dfa1e4104a082a442d221e910afb87fdc2f0209b704c1835143b2e1f070f2382c9c3d4e16711bd29a0dc1a6a1ee3069c85b4c55fd60b7849485bf43ae60be5040a821bc2fbe0d3f045f85fbc147e098306a2833443b2e1f070f53830143c0a0cd90b318df129a6f0c010b7e9b35c19da49373bab856d43b6a7fd6a49bc3004125216fd060887844129a1e4d3feb9c75c16b21f590677832bc1a8a0cd1341b87a9c134e0ba70f838321c3b0e1dc705f38251c182e2da50ab4859c4166216cd39eb5a0de180a3325060a877542cc66f070b895ff5e180216fd05da85ed4103e0cd1049497f1c2ebe0b3339eb9462c3fcd73d7869682cb42c7a16630fbe85c4c2b7a097b05bd8ae6c1a960ccb058a8296c810e09950aea5c75e180209290b7e875cc3e82088705438561c190e16870ec38325c2f8e08570ab49f35c132615930f4e85c643b397cd78b7e9f20c13056cd78b7e87afc2dfe0cff0ab79dd5c130658d79cb09b5c2d1af25e314908d6cae1af0ced05a687b9c2bce1f070b438771c1a8e265cbbabd465c9f2e1ecd067690d5c2faa5fc70589825ec1a9661833abd50d5ebaae5fc72b2b5755e180209290b7e9f20c13061d970bcb8215c98ae1f070b438761c189a08f50f2387b9c2f8e15872c7a8b1043e815657849485bf43ae61e9304c98764c1a3e09df0fb292e2c3c8e0cd71228822d414e54c5786008765c2f2e08570f8385a1c3b0e1e470f7385f1c2b0e0b4d16d28243412e217510fa053e5e125216fd1ecd85bfc19fe09832fe38765c172e17970fcb8237c3e0e0c870b438261c3eca0cd70bb385f1c17ae16670ab48c784932f165506a4998d2a32f0c010b7e82d642eb21f59065797f1c1a8a1daf0fb29f25c3e0e1e470f5394a5c695e156ea94bc334448a2163506025f25e95b60928ae4bc24a473021d970bcb87c1c2d0e1e470be3963d416621568a44bc2d94f54d7097a553824a2a12f5a670fd2824d41a6a0b35061a9979c2ec21f33067287d9416ba4316ad8bc5bf43c1a0a4d04c18334c570a0872a18bc200415fa15733d0b8300c11260c930b498597c3dbe15f10b0a877142e361f1b06a585d2c1296172b064d82aac15d6085b3eb8935cc2ba97a17bb7389194aad633b53a0b82afc2afe1777062785dfccfe650470faf5d05e18221e112c0b9205cbf8e5d66ac0bd7f1c15bd6817baf39b5c2902f0c010b7e97f1cc696175f21b382a3c13be1daf0fdb833b42eea1f410b838561c3e0e1d870f73820dc10ae0d4d0f068260c19a64e8b32d45d79e181a08ed21135979ef3ce0d5d2f735e79e16fe166f3d5387d943ebe556b19da89cd448ca5fc6af73c7cccdace7f673b73c200415fa16590f2c835643ffa0ce50fb287abc2b5e16152ed485c6c3e360d4b0ba58326c15f60aeb042d85aec3af215d505ca8a8b417a60cfd046482a92fecf556b19da89cd448ca47670fb297f1c2ebd4767afe39759cface1f650547876bc3f6e766731a550d9e3eca16debeb3c7d9415bd5d678fb28357adacf0afd0ab98300c11260c930b4985fdc159e1eef0f9f829fc17fe0ce50fb28597c3dbe4ec9057f9d99ec276177506768c6d42ea22640ad33c300412520afd0ab998e1c14ca66a7060187c4c11260c930b4985fdc159e1eef0f9f829fc17fe1fff05bf83574b7c277c73405944ecc2760aff2614986a42cc61f630ab48b694123e0d4527648597c2da61f1524d387d04121a5ea70ba68326419ea5ea30b398335c6fc216d6a4d3c2bd41512083905a882c8441c20d04af53c2524121a4ed30ba6833d4bd4566a785ae9029a8d4f3d9b0b7f5ea9eaa761e5d259d998ea954f1ee70af387c1c2d0e1dc706a3855a45b4a7322a653de89ce94f613b067687b9c2bce1f070b438771c1a8e2da504b885d44636940a7840082bf4b44e0a590b2c8796412b20ab70f0785ebc18de0b6f047785bbc3e021ffd0b379789c2ec26627055d8352c3f960c1b05ad87f6c101a740b309d825bc49da0b950ade8c88494815e278ebc85bac11961ebb34059989ee816613b3d13cf66c12dd5a27aab58ced44e6a24652de38797492754227849485c1c110e0a870f838321c2d0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6505e785f3c16667d3f066b82b5c3dae1f0706438261c2e0e1dc7044b8765c162e1de71cc09e1fc2e3a0c890544855a4f92e1f410fd097a9af0ff0c010b7e833d415ea09830fa085c3473b5407f8f1487ca4115251deb7dfc765c2bae39811a0855efe12521e67066b829cc2ce608350f1a87cd4f5ee263d0f12855a419b27649059c85de2eb7f0c01049482a24a57e1f07066b829cc2ce608350f1a87cd463c27af7131e8775c17ae1569064385a1c1a927649069382a1c3e820a613c5f54afe180209290b838771c124e7c970fa0855a412920a610b2a9e2fe867e0a98ac5fc3004125208b50b1a829cc19ae0ad70f838321c2e0e1dc7044b9f25c12ce1569059c835241232177905ce833641ac27b8aa19fc26f4b6897d3f8539859cc3c965038a69fc7c2410520ac7184287c1c121a08970ece5a4fe116a489116ce829caa27f44e129f69824a827f0d5f3f1fc567c2da61f0905128799c3e0e0b67231fc2ccc3c921da4ad1fc297c2da61f09291f5c8fef6ba0abaa91fc24a414260b330f249a4d410520ac704e38571c3e0e09870ec38771c10ce0b6739458355c13ae1569059c859ccd2ee17790bd1878d4acc967df8ebb85d7c173e5bdf8f249a4d4ae494bdf8600824a42dfa0b59046c85adc10de1daf04d785b4c3e1216250f338259cb3bf1f0706438771c2d8e6caea8efc2c4cc3bf0b7b0665826ec53f95edf85059bb7e2c16768aa76fc7edcb3420bb6ab6fc2bf42ae60803060187c4c11260c930b4985bcc3de617f7046782b3c3dde1f3f053f82ffc3ffe09fd05fe85dcc19e64aaf39779ad7c2f3a4f5f3baf83374885e172ea7afd5d7ceebf09652daf55d7ef6be0cdd2caf85cbaf6bf792f2dafc33742e5d6b5faacf90d7c3f4a0ae53aaf8b8ba86bf599f36af5f57e73020d1119905b57eb8be172f3aafd657c3ad2442f055885974cf1d595f8400878a42f5215ab05d59ed3c1a9608cb261a832ac19d6099b0fcd825ec3e963701047c87de42baa54a10b8a876042d8a15a105645717e3e920c590f149c8d4424a1d693c2f5117e16667af6bc2fc24a4f9266e8d0b838221c150e1e870f8487c1c190e168704c38597c19ae17670be382f5c2cce16150ab48c784afca69770b8d87b7c1a96172b064d9753c8e49559f85f49d27cd93e6e9f2ccfc259418ca6aef0b975c67ef92608110b839a1543e0e0ac704145ba7ef25e172f22278232c3e9648af05bf8e6042f2e08570b438761c2f8e158724488ac54e4696c9f8fd29e4bc5c5d749f849490fbc2e5e09650b2e82dfc73021da305d18765c172e17970fcb8215c3e0e0c870b438261c3b0e0b870f2382c9c3d4e08e7066b8229c2ece17c7055382f5c2cce15870ab48c784923e0ce50fb28597c9d9e1edea48fdb5c45b4a6a1f300f8326c1a961f9b04bd930d42baa17131b80830542cc66c05048f5a87e1802092904ca876542f2a1edf0b4f82ccccc6a0945053982d24196a16d30fa0857a413d20a95057a878e41641601f8eb9972c43dbe0b33053985b4c3ea61f450485879543b4a15a505a482ce43f72205104a28a30a87df1f49049482b94f5de76ef062c9f24c2e0e0a870f8385a1c158e17c73527855a43d9a0d0931b2820a43b2a1e490f6f5dbbe18ca464f0f6f82f24d2697aefbaa783194d5df464f369a87b7ae5df1e29049485d84fb5e179d243782fa41a52636f0b978b8bca7da0b7f28b687e7412960b4b06a585d2c18b21f3b055d825ec15366355232782b1c3e0e1dc70ab483424975e52e50b0c87df2c6df092904b289cd42fc208c906648252c16960b7f06a585d2c7302171b04bd82a6c3b2e1797042b85c4c8baa1f070b438761c2cc61edf0f2387a9c11ce0cd70be382a9c17ae15870fb282ccc2ad22da518f0829cc2da6165f3c9a87714123e0c153602521beef5e172f139a877842fc21f4b046582eacdd5e38c0bbd7c2b94a7da0b7f1e10945b2f75f489132aa56ebec38662acb5d7c76f43ef94baf8b1e822f46e02091f054a93592fb5f79af3ad783374ea5e172ebad7dd4bc2e5e2e2f2a9791abaf35f1e29275785cbc4e6a1de10bf087d2c11960bab0bd49babe3ad2678ea757c7d245c5e1edd1e1091abea2da0b7f062c9aabecaaa3980a557def3cf15e1fa504b2859942e5e54af0b2f5b2be912215690424820a2a95f0cdd32a79a44cf92578afae9785cbca65e40aea457c5bac15b650af847c9ccbc3ef140af9717833744842094b1f488232c2dd60adb047c87de4e65e0b7f38e19a53ae65f596d040054cbe2ec22e2f0f6e8316484a95d2f8fa4918bcf25e752f939a954be12960d4b055d8e572f25f762f06a58252cc89e712f840085aac2dd615c904e4823e43ef20bc134c25d8be3c520cab055d8c2528c5f5fcf22178e3042b567b4f06a5832ac19d6099b0fcd825ec986a15c9047c857546e025784a217c20047d2208cb0fa585aac2dd615c904e487de413e26984afe7c78a44e6a1de10bf087d2c11960bab22675ef3e1002179d366787e945c5e0ce50fb282b942cba165f0f6f93b3cdd9e38c10ad5876ac17560d4b0ba58232c19d60a9b0fa59f5c456c609d90ec05bb3e1562474ea767c76542b125cb1064d82a6c1a96174b0655833ac3f360b4b0aea89cd456c616c505645b33edc9e654f3c679a584ad0a172ea267d1d3c2f5178cf85589d53c3e92165d05bf9d02ca276613b057f930a43ec6534f23a78e304f69e7544a3a7c75a4a12d7b4f8ad58352c19d608f92c5687de2a69f1e290694876f4b28a5d4f84ca85d54c65a0b12baa7c5cbc18b27234b2a7c25942cca172f30498597ad29f172f0fa49c8d48a464890b0a7c25cc3ce61633100e8a98adc9f77b90b978597416fe5be136b85193e2cca0c653b928597ad49f092905f4855a41a1208290f44879243dbe1d9506329175456424c34b227c232c889f1ebb1cae5e13e98ea0c00ac27c79541215684f8f149be3c11fa5b2d04dd85fa41996162b37b95be3e3c520819050c9702aaf1f3fe1040059e3e18020929057e855cca12e0b2324878300c3e26) (ReplayFast.packedGroup 6 0x1e9304c98764c3fee0d030f818797c1a3e693f0f8a87c24144a9ca104b387c1c190e16c77c5079687b342b9a162d0c5b4c3ea60a5f57106e6862da60bb6ecd0f8704166681a10af78297c60e6693f7c50b58843e0e8fc1066bb06863e6a0a72c0d0c24a42dfa1d737a508218c14c609030b818787cd27e1f090f8aa72843e0e1dc77c50855a42d8e15c70b2a82124190e1d8739458259c13ae0b390f12829cc19b208390f9a85de5fc420ceb114e82a7b39430a1305638795c19aecd212b567d286d27e30737c5087c1c19ae0a730f1a879252a41f8a18600824a42e0e1dc705b39e13c2ad21655042485e948d5a8120c850c3004125216fd0eb987f74187a1ef705a787dbc177e09ff0bff834bc18be0adf0b0f85b4c3e2a1f09068e8345c162e1f170f838321c3b0e170705b38765c15ae1d670f12830e4107209830fa0834cc14921db978007748617ca17e50ff2904fc105dcd218494820a42c52084917008ac532a430c0118399a4fc145246ad709087c1c19ae0a73041a87cd463c2263d05eb85e942d0e1fa13c7278486180217073e4ba04863f421f40ff10c30042e0e17a70fa0826e43b09ae21f310b5884912217c734d69148bac4347c31c82bff03cc430929059987924d26a82210ab485954e52af2215510c7c1c10ce1f4529b17c886158e1e57066b91ab48beefc210f1a879cb04437af722917f086180245f70b2a9fb2c3ce61f410f9a87e84c949f4218494877bc3d3e1f150f84bc0843e0e0ac70f3382894118a0a670b4385f1c2ad2489135567c08612521dc70433855a4912208c50624977e41449ffc1b8e18f08cc559dfc1860085bf42f6a0b9f0f8482c731f83092918399a4fd27820cd70b6b87c1c2d0e1dc7043382d9c2bae0ae70ab48c7842caa0849065a876943e2a1f44c9e0c24a42ce60a733d7b820d43c6a31e10ab4898f417ae08490b43820a43b4a0a670f8487d132b831d7318f08c00c1215c5c18539859cc63c25d631cc076706194e16a70f838261c19ae17d71dd97c7063d4e09a70f838321cbde9e1c18494879a5bd81c1c18494875cc3fca17df776077b062bee1ff7276f7bb062b3e0d5f0b6982ccc3c921f09062c8c2141051e6c18b7e85c0cb47dc6c1842b88a843b0e15873e4976b0648ca2d156ea087d25a5821f7d069ea09041625d2c18f1482bf42ae60a7d7da082dcc3b16178b0589825ec2af61d7b05bd8352c2e9608cb06658252c3c761dbb14b282dac127608fb0b7582b6c2e7615fb052d85bb411f21f790aea858542ed2e741042eb7d042c860a430bf677d06e6ca1e530bf67bd061802092904788593c161e0c4f057283514bf45e741857ea6905e4824abd04ae7ed0650420d4b04a5856ac173617fb0589855ec3af60b7b0ba58232c19960c6b0b758296c11f29d410fbc775063ddaad40cea0c55cdac8215f2d6a0c55cc7d2208cb0fa5822ac2d56176b047585bac11360d5b056d85cec2f760cfb0afd823e43ef2484d762085c4c12f6157b05bd8352c2e960ccb0ad582e6c2ff6296506358296d04821f7d4b2082dcdac830b153dee6590615fa15730af98762c2f1615d50b0aaa90534831eb3052182d4b5483f241255e99e3c12b9f241857e8580ce6ca1dc3055c85e34e1f6095cc120c78a414fa0ae90f9e85cf495f5ec418400878a415fa157304218580c2b862821045c85ae415720d4b0589876042b5615eb0bfd855ec2b820bc10ba5831ad4082088b05749c3d3408315730fbe94acc2dd1ff818400bde0415f9df818f148b4d42c324734d7c0c200415fae7817bc0c59643cb231910bbc65e062da241c2f3c0d01fdb7021fa5057296875d70272feedc0ed00416bacb80f5c0c7f3c12ca53fee5c0ebc05470215dd0bb7878fc3b7e1dff540068e073b0216e50fd78777c2c7e173f680067606125216fd0eb99cbfc2cca0c656740820f4187a1f6f05df827fc2ffe0c5f056f82ccc3c92159d044b8325c152e1f0706438761c158e0cd705cb87d9c7a2a08b50fea829cc9c2617a505699a8d39d030c010b7e8284df90217410bac8236410de0cef04f782c0c110609af0ed7a6c0416661e4905d282d9c2ece1f0706438795c19ae1dd74140c5e8ce225fc818494875cd7102e4010bf287f942b3e0d5f231f82ccc3c920b670f8382b1c19ae3d15045a8ddeb710316fd0eb985a0c3d260993060587fdc3e061e5f04efa6c04d27e1e491e8aa0206138e15c704c38761c1aae09d720d66bc06b43afb016380b9c05c802173f6d8087cbbce031faf6d808273b8e0316e56d80820bbf603163f0697b6c0612ca72fecd80c24a43ae6cd010aee820f4187a1ef70fb7858fc13fe17ff397f8319415be0b330f2485674112efc01064b734062dfa1d73588087a0c3d2609930ac98764c18161ff70b9f877fcd27e72ff0b32831943cbe09df0f24934fb62030c010b7ea18042eb208d90b5b87ebc10de176f06779cbfc2cca0c6504d7876bc16661e4905d285d9c190e0bc7244895c930c0309290eb9aa0042dca17e50ff2859dc3c7e0d3f397f831941abe0b330f24918fc16ce17677e00c7c1c190e0ac7066b8221c172e2b151cc08fc741451b40184c78353cdac672fef200ea0043bbe1dbf0fdf9cbfc12ca1665063299f7c145da801a4ff96875a00251def800c29cc106a17a4e800c29dc127e63fef000d1ffc562a60931cc08765c2f2e1f070b4382b1c2f8e48913c2751ffe2b0e3e05348956ffe18b20d111b028768cc12553ff91f08dc5ac7ff4bed0fef917fc6e2e1f9b062d8352c1196094b2457517fe2cca0c6504cf96f7c12bd49ffad0e95bfc3f9e09651b8b87e6c18b60d4b04658252ce25d56ffb97f825942cca0b2f0f9b82f3c2da642feb97fc919419fa697f047e50bfe48ca0cfd047e858f4137a697f0b328319492fe0bcf0be7858bc16660b130ebd8af143c52097b0ebd8352c119615ab169a82b6c2f525763042682fa43c5e1fb53abf8225419120859046885c74c7861de8babfc24a42ad258bf3d7b9d6fc9746171cb4bfd668c8345497f8600824a42cca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7b0b7582b6c199af0310b01a20c63bea16acf818c200415fa80310b21877642f1a0bf50ec0600c6100217790f21859d4191a1d810f5087ab39fa30c891bc263f46deee339cfbe8c2bf42dfa16630f31834142c060c396da861f4766a2fbd1a3ff9b5c377a38dd10f5f76f463f7e167f33ef7af4611be1f9f0f249c67b17a30cff2b927cf463c5224651f1285ea47b3683d16b689aebb07a32b9b05de87df43ddac1d0cee8c75edfda208cb0aec9ccd31ba30d4506889c35b6ba308010f1482bf418bac1d10fbe82ef41032161915cdab94537224735047c87de4159208cb05e087d2c165617bb3a667074614fad6d13da27fb4615fa097b0ebd9e6d41a9608cb0f0385bac3f1615c30fbc75b47cda21572cb68c2b9489c1e6d1844582a2cba9e25e10b897eb46ef8e174cdd68c5bf4caaa39811d8e9104c158e09c70ae38d53c3e0e09870ec38575c3bce09d718f085d343ce608c314a17b3463de21de8d668c5bf41a220c110f089b5c5f6a21707044382a1c2b0e1f51054a87c1c190e16870ec387b9c16ae0cd7041b8331c192e0bd7042b8c7847302680b067287d942e92a151103187d4c2d7a5f7304c17dd463c8e0d470f8385a1c3b2e15e732d671d46e12e5c970fa67ed4618023e01049476d4615860982cda8c30042e0e08970fa0859243b39f3518676acd473aa2245116d28771c2f8e1f070b4387b9c150e17976aa8675463c8e0d470f8385a1c2e0e1d970af3b5546730230c2caa8c2bd41112174d0b8e824743ea61f1d3aa57654611f21f790aec827645631c9518bba833b4157a0d2d0b388353410da16ccd0a8c5bf4142665a906698260ced6a206306768278b5ca30ceb0b758352c1196df8134217594698ae39813a53799461a6a173516d2821642f8e1687054385e5cdae239813a53986a314a31e9f0f6c85b645631d251860085bf42e820b590bac87d6411b216b70487821bc19de09ef052082c0c1106ab910fd2824d41a6a0c351232aa144195e377541c88273c11ca09aed428c78a412521ef91f1285ea417d2eb9104e787d943b5e15894dc882b243de2a7910ab48771c3e0e1ea705028598c2e26097b22729811b4f23ea910fa88769c130e16274d48877a3372321910b557ae463e92a390d5c8e8a44135e16651232bf6443e9283910657a8e463dda53233d5160e4615b234c4fec8c78a4139e37750657835147c4a17a905f4b56454b222da4eac8c24a5b322156952c8c771c3e0e1ea7341b833455121d9918494875cc3f520a950fa8baa443d4e09a70ed387c1c190e0987046382d9c112e15d706738589c2c6e31e15548832d42e929a910ef4aea443ea6161d0485858cc1896159cdd48c75cdb122f1c0cd48c2af55121ea9186a2b224355231d730599856942faa1e55048587d4de382c890d148c75cc198a889104e78ddd448ca0caf0b6987c54184a1e6704b38559c3e0e0c870b438575c15ae0a3718f0829cdb12316330485a498551233d9b0ab7722463ea20c04c448c7d241426ef110f8485b4c2c4a1e6704b387c1c190e15d704ab82b5d0501ef11d68883125d6221dc95e887dc463c5248bd049e82ae450421f7d0fbc8352c2dd615ab0465b7e042f51eb11849487c2506221f070ee3855a4112a082504b38321c2d8efd10c188c2b1dfa230d110b146f4462c6a489104129fa8c3b8dad11862cb5444112a09092efc82093aa23a5110f8485b4ce581a5118f14824a43ae61ed30599858cc3b5e0c65470887c1c3b8e15d70ab48242c17d20d0b0bd48ae6c3b560bab05ca85d2c11961f2b054d8346c99d98e118563834441451b6118f14834a43ad2dac10fd287d541aca09650b32831943dda8210f508c771c2f8e1fc70f8385a1c3b0e0cd70bcb87f5c73027112e108daabcab2982118494875cddac231915a70a60443fba0c3d0f7b82d3c3ede0bbf06978317c2da61f09062c834741a2eebe1058b660475022090f5d306a0461252a011053487d3c2d9e088f054796684181da011d7f0b7f85a9c208bf77f08567bbfc31f2f05e7bbf862da68fe0d7f0c5f7da9c20a2ec7f0c24a43ae6b3e105f287f942cee082f0acf87c2418b20a250f338259dd7c31f07064385c1c2d8ef3e1be49858a367c3d4e1059787cdc179e17cf61f0e3b84151208010600824a4166658bf04ae82235c3c21f07066b829cc2ce608350f1a87cd463c2445f131e82f5c2ad276490b4382ce4150e17790fa085b642e423dd4f0f0c2004180217073e4b87d04167217210bbc85b647ba9aee18ec09139412f58ee18600824a42dfa1d730599962fc12ba088d2bdf87c1c3b8e16e7044b8575c3c6e7c970ab48c7841672165506a4829cc2ef20ad7066c8321c12ce1e25064a8242c3f7a0a4b3d45a8d841739b4e190c885ceba9c309290b7e875cdfec216830f498264c3b261ff7068187c0c3cbe09df349f87c2539421f070ee382d9c2ad21655042487693fec3fd614fb087efccfbd9f61f0e0824a566c216df0f4f87c2418b2bb610f8382b1c1052635506248b804f925bb618eb985c1c2baef0213e499978c192a20a318396cd862dfae3610481b9b03c6c30b337a5068d8612460d61063687c33fac3b9a10b69946b4173ec5a0f6b0e42858ac2ba6170b085f3c1abe09df0fdb87a7c2da6f420e2b0c3004125208f1067882bc4111e0c0f058787c542da60a2504b38321c2d8e61a0f0b0c24a43ae6ba61773082f942fca1fe53f1f820bbdcc30c01049485bf5b4c215b50ebb82e7c145e16d30f84b7f041a2e59df058b6e98697be09ceed30fce843e5e0b2f0f9b8573c179e16d30f8a82ccdc4c192618f71a5703c4c3d9c178e0b7184116a0a73151a8335bb8c30c01049485bf52f42bfa10f838799c19ae0a730b39820d43e6a1e4b18f09ebdc4c7a2aff05eb855a4ec921687061182a1c13060c3904a187894140a0a890b7c826e43e81bfa184948771c2bae156918f08595414e616d70b4382b9d174197a18494b170419ae16d70f8385a1c3b8e15d70573855a463c2165545d0c35141969f3a18b7e875cdcb42) (ReplayFast.packedGroup 6 0x3fdccca4c2ac5e291e94984e8879c352931e29040c85fa43b59f149d0a485ebc17beda88c8a4c33b42eead650d0a4e062410021e29057e82915b5120d13055a87ad4136a15770bc7856fc2f7e0c7f04408598d5f121f5d4e24a892415761ebb74248352c1196172b0fed85aac135a09c90bf485e23449325e30b5f833b4e94e3f15049a9df1b38936d71340585c1c150e1f650f8385a1c16be1fe70bf385b35d0920cfd12f1858f42d7e0ced188a7a12615761ebb0add8352c119616cb0fe587f6c2ff616ab0b2d826b42d5a520b04e4857542b2a9b08d7c4c23b547120c1136b885c1c110e0a870ac387c1c190e16870ec387b9c19ae0cc7064b82f5c10ae31e1060687d74763a0d4d0fb2a5a234713e9890f9a824d4128a0d450f8f87fbc3ec616bf0fae944ec3dce1de70f838261c99261ed70ecf879cc15b20b330ebc85ce416bde9898600830343eba513b7ba8b1d443dce08590f8399a8de9120970c0c4c200415fa16590f2c829143af1ee89867585bac3dd60d4b04658332c2b56c308cb44c24a42dfa6817067a87ea413061749103176a2799128a892cf17aa262ae625e305b19c8fb15130a456644891943b7617bb06a58232c19560bab6d047f2262e0e0d470fa08354412e1ec899be0856cb591316453f2973226148a3c454d047d2261aa22b5eda44c2005f61215ab05d587eac1a9608cb0b65824ac1956171b046d82aec3e960c070ae48272556120cfd047e8d8b5de12b3097f84c21343f1a17c10ed087603de130801057e859641ab209010ab9856f463ea15f30b0482a2c2e1615c4fd84f4c255612db098522a942336131e290bf4828c356130801057e85ad43d6a0b8cd984c2a8cb4a5d309856d85b6c11960ccb6184c7aec3d568908fe84d45b5ca11bd09856e96f83ba1349ad066891a4c166216f97da889614152aea910b71834e3ca131d6d5284c568d3411c50984bd875ec16f60d4b04658332c2b5616ab04dda2427b41208fcf884c568ca2da48aee884c58f43bd191098ad582eac1a9608cb065587d2c4e6a15c8ef04c78a4167a173d239682ef42f518e0986758236ca15db609939a9c4bbac130acb28b665826110e57510f43698266e2e9a090fcdbe82689ca516cdd04c358c2c05da09bd49878a33413af810bcebf0242dca0a7704c787ebc2c7e093f0b9fbae04a7fe1fa522ff7f027ff025a1d0494875cd6c22dcf10fee820f4187a1e0b0f7b82d3c3ede0bbf04ff85ffdc5e20d2f0572878a59be20c5f0b32891947c4a17a91ecdb2fc43f3a157f57f882b7c3b2af71115cd82ef53ba20b12d7f8c79241666159d044b8325c152e1f0706438761c158e0887063387d9c562a1f45231f87f541451cbf18400878a583a21f7d0b0c82ef55ca22b9b047c87de4917a473504ec85ae411961f4b0ec0737c6198aeef1056f879242da60c010b7e87c241a3a0d17058b87c5c3e0e0c870ec385c1c112e1d970b638759c133a159d0414830a43c46163504308260c3c4a16390fa07bbc63c520c6512328e5947c4a17a90eca8f66d75e248bd7b8882ae55ca21f78dd78c200415fa7465047c87de415720cb9358e8210c3bb2aee10b8978bc63c52096512328f8942f523d9b5ae8773c7a4a2f3d10fd28359412ca166506328d2bd56e1d4f1856385b1c3e0e0c8704338259c57b5f8f1f87882b1c2d8e1f0706438219d76c209671ded7c3c610521629062485924f92616117da885c1c3d0e08950f838261c3cce166715ed73dc63ae66b25041487d4c158e15c7382a87c1c3b0e1fb3043382d9c2bae09d72c27998d356e31e290494875cd95621ef918c8ad3847c4a17a905f4bf6c5cae217e50ff2859dc2b1e0d5f062cb07043c92463f04088daf41451e571f0e0830041252be7105a0823c419e20af10fa785b3c3f020a8f044783164105216c7382a8321c2e4e096713a09118b7ce30929062ca21c5b7a2bd31453887a7c3f3e0a5f0f2482ccd04421569046883424157a6b25041491ad43ea60ac70eeaaa88314e3bd316938a2f4411bdd2718494a31c42dbe1f090b69a51c42ad2bb610be387c1c2d0e0ac70543bcf8318e316fd2b928240db0e2e6c0ca38c2344112a0abd1bee8de14f9262fc10413761c63c9208d1044a82424157a46b4c438c22341a22b7b10600824a42dfa15b50eda87afc173e0ced05a687b9c3bce1f0704c38771c138e7594dbd8c5bf43ae6a3b10f498264c2dfe09df0f2f8da1419da53950524828a4158e15c70f838761c3b8e09d760d08a9034763768b289fb08443d3dfdb1849482cbc181e1f2f0517820bc3e6e1e2f0be782f3d63620ced23ff9b5c53aa2ea110ab48b69411a20c7104e882c4c12f60d4b0ede8b0f36363162f0fce82ccc2da68fd17f5882af587c1feb18494a9ac42ce60a73222f878d463c215690aeb8234419121f070413877a34d630929066b82b5c3e0e0c870ee38309c2ad208d167e872ac63c52b2b110927cac63cc61602d958c24a43ae60be90edeb7485f961c2b19228833b53aa1fcb1e2b0a78c5c382e5316de8af4c5a9621e1f0af7966843bddd4b1f458879fc3ebe179f0668831641a8a1e4938cf923f48225e8b18b7e875cc3f3a0c5906a2bbcc43f460a63067f8297c19a21f15799887814822628d504d37bcc61252fb310f4f87e7c16660cd10f24a08842ad20a95055e834248d69fb318eb9bccc4f0267b4506858242c8226163325017ccc7d7a2161104089f24c19a2fb510b8387c1c104e41c2de98c5bf43ae61e9304c987c0c13be1e5f40409a4fc3c92719f2089794c6111ac131062c834451262768b7498944fc2bdde93186a2944fde6a21f9ec498c5bfc1a3e1e5f0668833b41a8a539504b8704c6180216fd0ada876d577a2081ecf18c2cbc3e5e0a2f0f9b878bc2f9e0bcf0ae787c5574620ced06a2a1f430c630b4904dc85e937463162f0fce82ccc2da6f1c1066883514f68a0d0b157fb08c42e26dc3119af708c62ae6088b7be88fe143ef9dc31857e855cc2e26097b0abd875ec697a0d4b0ba58232c2e16094b04ed87f6c3b76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c22de8cc300412521f650599829557a124ba32d249df1c4c7a86310fa0a55458a3361a90ab4614663c521795060c87c7c3d5a09450fed820ece94e0d4b0ba585afc15761ffb43d46846618621dbd0f56604675032159906aea8864148a1eed04b2878a54c321de12645878a5591217a8f30cc7d4da391a619d12482aec2d760d4b0ba587f6c2ff634010beda50655fd2740b0f9e824d474bad628f10cee0652e51a2198f14834a4148a1eed1cae82aec1a961fdb0bfd8259568321de134276d0672832c4193a0565066c27616bf440c96ea3883309356b14a2064ba51b819db94824d4e81598198fed85fed5fd1a819861782b956031881985b1abfa3e0331f156a786c06613bad019cff4822d491221dc70fe387c1c3b0e0cd70feba1aa33fd316fd2d09875cb5fd315730af9856f42d59f7e9856c827136fd30801049482bf5b5d21eb504da8280c3cee1d8f05ef85efc18fe0d01044098d54158e16c70f638571c3e0e0c870b438761c2e0e1dc7043382d9c2bae17870b938351c13ae7dc318f082c8d8dd216496774821c411a2156905f49a5dc16be0c650589825ec16f661df06a58332c3fb63401052d826ecbd8609150fbe85754137a09953d4573ba6125209d10b18855a43ad20b132f0e93b0cc3bdc6e9860085bf43e821751787476ba610020afd45b4859643cb20959045b8283c2f5e08ef0b7798d54158e16c70f638571c3e0e0c870b438761c2e0e1dc7043382d9c2bae17870b938351c13ae0c010b7e9f70c63c20b2373b4821c5bed21f417874c7bd42e1292a9059098f5413061e39046287f0c2da63084efb4c24a42c9216310f18855a4155e0d0967b88b4842b2a15aef3b4c78a4125215910468855a417d269770ad78319454e20915109262da7c6d209f70ba7a7d2526d315a3403478da76ad20b2376b4af5a42b46083edeb4c3004c2760ced48d47b5a6c6aa15c70ec38275caf8e6960dab4c30042dfa1d731e108be15f4d2826904c98564c18160ccf0f8185fccc6aaaba9056387b1c3e0e16870b738225c132e0d47111097a4c162651df05c08592412f69b510ace8352c2bea09bd04ed87f6c3efa0ccd2f617e9a610021e290b8887c4411220c910589825ec2af60d4b0ba5982a43fd6a2698bb1834543ff182698400878a540d21e8f0f0082ca4c6aa0b130563825ec2af61f0706a585d2c2bae17fb05e587fac2ca2e8694c34dc0446979e8698eb98342c2ec60d150485820142c660ad937a08c1cb40d3fd097754701a62afe80699e10bf423ff530c010ecb8215c3e0e1d8705638561c2c520a290b8497f63af530b330f24828a42b3a3343056361ea63c5215730b0c821543efa0b3d0af96aea6111aeea8e5d4c7e94126a1f65067285f3c179e9a0941d48d2bde65183a9e254a02a43c5e17390676a754481c61dcee6d4c3515ce518da984bd855ec1a96174b0af58276c3fd60af90666a0d24c151b9a98b7e9f57c63c21f4d1d809470c3ce589a9860085c1c112e24d50fa0646a65682344113da686a6158e09c740d4c7c1c130e17070ecb8779daaa1eea9da709477c3e662de6c754c24a43c8e0d470f8385a1c3b8e1ec7122671aa615cabad0c354d853c3ae5faa98b7e8354410e217ad49548260c1266f8a9183987a743fda1de8c954c5bf42e860b43059070aa618020929050985c1c3b8e092705f38285c3eae1f410ab482b34161a09310bde9e83c8ca9c4a9c05482ae5c151f8a98eb9828d43c6a1dd50f4a936b412e2090b0bd687eb42e660a4ac854c5925b051e0a998c882b649bf2bf28c054cc64415b20b78df94c20046e021f63056c828547552157b06608ee136e530c010476a60a32e5308ed4f6479ca6125209713d3b8ca730e531d73048587d4d24c1db299210a4b23365309dd70007aca618b20d45615872ca619dac328c594c21942e89f3298f978573c3c5e0d4579a8a8ca62ec29a08e194c351566a183298ad1a7d24fc46dd298bbf8347c19da0d45166a734a62dfa0ae518f09cf0c10527d1d041187f0c3b3a161d05397e4a6164667f2dc94c3004125216fd48e4a9b25c052d6290ada876d42f6a1ebf0ba6833b43dce15e70f8385a1c3b8e089706a38b69412e21e710468a5b242ad1d629ba5387ddc15fe16bf04b7830fc149e1f7f0522825b50852c4290f1782595a05292c904658352c17561ebb0ebd8201df853f4290f14855cd5a9217a90ede87df411160d12fa14c55cc2be6b34930418f2f410aa474ee214c31648f8584298b4c856648f861e2eec14c3125f6a19829cf6499a8c3dce15e7384b87c1c2d0efc88e814c7d2c2f76a2c8f014c3004125216fd0eb982d0411e20cf10b788783c2f1e0acf0620821a42c9e0a45067685dd4c2761ee704f38579c3bce1f07064385a1c130e16470f938765c14ae15d70f1b82c5c1a8e09c73b7d82c742c7a0cbd0485b47241a6a0b3505ea879c43f920c0f0acc8334c2f661f6504c1b27241962096d0bf18919440060a4ae4e4ca14417c60a0d05dc8348ba3930cd31c216472618020929054885a4411ee0ced309d8d60414e19ec9860085bf4119a1f4d057a833d4141a160d1ab065b2611320d1904ce69b262dfa16830b679d29c2dfdbac98f148259525920d4b0fcd825ec2baa17130bca8ccd4788992c984a5876ed45933c4577a470b261802092905488264411ee0ced0bba8fc545c6a0d2cc664c24d4e94df4c98f1482594788a08a30edd82eec2f76087b06a585d2c119616cb0655833ac13361f9b0f9d825ec3cd616fb048382eac100e0acb0aea85ea44e6a480acfa4d7b7c3ae5ef49939aa68235e936edf0eb973d2612521d73061e828f4169e09ff063482fcc2afe0add2c037ed2615fa1e190b42856242b860832d5a4c76f43c31cb49860085c1c108e7df8d9a4c78a4177a8d48c9a4c78a42ae61f3d341170d263f2a0884c1a4c3114e1c5fd49840082bf42d6a1eb50ec67b52612caf548d6a4c78a41a526ecec6a4dbb3c2f51f549e284ad225dd12c549065f859bdb511c549dca48296414deda88dca4e65241646) (ReplayFast.packedGroup 6 0xb63905b98342d0f7215710eb882dc42ee21ea9059b8583c3d1e0b8f04a785d3c199e1e012c5ea89e42e26097b0abd875ec16f60d4b0ba58232c19960c9b0edd829ec3e3608fb0b5585bac1376fa790ac1a15e59cf2170b0ee287c3c19cac579047e85a642b320b5d5f6c8203b8af309bd6cbc615e62ae60ad50545833f3b2f30afd0ab9b39e42e16167d0ee2bd0e43e1e0ae50f6e85b4d25721761304985bf455fe0983049985f0cd9c6bed8e73cc33f444ee1599046a8314c101e0ca50f8782b9572b20c8efd3cc2bf42c068279059e833f415aa227706a98271524f21df50fc6649e614f21df505e1689e63cc60b63413cc2bf42ae6987917c2823f419fa088b0b89825ec2af60d4b0ba58276c3fb61dbb04ad833342c060b7563dca6f6330f316990acc82b54101e0ae50f6ebbee4162615730abd82dec2e960ccb0f8d826ec16fa170b611c7bee61626097b0abd8352c2e9609db04ad8333416ea90b963dcc2ab43b1987b9df9c85a643d3209990acc8235415aa76ed0400878a42ae60b110b8887c4411220c91069b832dc18ee0af704fb82fdc2c020b010b9b82b943dbaf5596e5cabae533720adb046587aec3af67a6d05be666e616260afd04bd855ec1a96174b0b958326c3b76095b0b0182dd454c21d8d0426856dc3b861761651c6bae615fa15730f3185c4c2af61d7b05bd85d2c11960ccb069587fac3e3616eb056d826ec10121ff905be87adc2e16a2b9495cc21342c8608f8d15cc5d85ec721db70f8485b4de171dcb9857e859f5a1721e630b89855ec3af622770ba58232c17260c5306218290c3fd60adb0edba0d24109a1f090f5b85d85e17316295cacbc063a1730b13485cc2bf412f60d4b0fed876ed37b21602df9cd477c10021e29058887c4419220d37065b831dc12ee0af704fb82fdc2c020b010b9482aa415faa339055d826ec1a960ccb0fed876ec16f69bd9795885c4b46730afd0ab9833f41116170b054585c4c12f6157b0ebd82dec1a96174b04658332c2e561fdb0edd834ac3e3616ab056d8296c2baa9bd90b0182d7502721737040482b9418b2bed97b1c876db027317e1057e821342b9209c90b21858242f120b250ae27d8e62bb21fc4db1cc55cc1626097b05bd8352c199617fb0f03826ec2be6e239046abb5643f15ca398b9b82e2415ca0c5932ea85a942f6de239f6ac823f344731653611cc77157db21f0efe1cc242c2d2a8728ee1cffc2410019c398ab9833f411fa170b0ec5857cbe87308010f14875c416e21ec90407690e610ea1d8ce21cc76ec10f60d4b0b6582b2d1c119839860085bf4156a15b50eda825dc171e0c6f0fdf859fc148abfd8e01cc594c3f898039855d82ead0ab1bfd98f9982b9419ba096d5bec82c8df5a215a3055f6df66d9463e9d75ec8f08416261d7b30ef8232c2e76fd0904ae66f663bea09acf5eccbe1567b2093d067e87e75dd51b3d98ab98c78c48421e29057e856ac16b609db0fed8781c199a95d90ade9822c3efa16ad069e8270c665995d98fce9268bcbb30c010b7e87d04161a09310b24b2d2468460c2361546a76618b2f1d90f96afd63e3b337010abd85d2c3e360ae5776cafb6503b31f0f050abdfa37db31f090b6996f7df1e1eed9863285994191e57250f877db662ec27c930b8387c1c158efad90f878239575b1fad98b32a0e4375b31f090b6996f7de1e1ead9ea6c87d255ab2b2d931daa8ca365b334af0400878a42ae2160f0f4782e3c129e174f066785c041952084f062cb55657eb20c0d63547536610021e2966acb6ca42ae20b370b0787a3c171e094f0ba78333c2e020ca90427bfd6541b21f630f9699c6341b30d0f5fac8351516b1ff598bb09282b7eb30afd149099c641626096305b1825ec2c06ed5914f18352c3efa1fcb0af58306c3fb61dcd067c85ab42b5a1dc361a4828c316b308ed6ecc8e6043b2e1797042b87c1c2d0e1d870f2385f1c2b0e2da573947b5662b7a29e2d6acc2cdddd51cd598b178203d5751f55985b182cf4ae45d5598fb1b15632ab3160306b187b646d41c5598f96989430ab30cfd6f04823f372b31edd2def765662c060d6304897a56619d61f9b04bdbc16416f1f1598bce95c9362b31573056ca9e6489420af905caa0d242be5fe59849a833943eca0ae573cc82cbc179e17cf051787cbdd4b21e2f692c8791c3e0e17077bcc858bcdae20ced7a2c7a9662ada9a090bb090a4c2c5e5b6365d4749663d9aa2597bcc858bb44b30ced6e2c8573c48a2096d51947716615b2a79904b682c4d4652e94946d47d1663eba9d50da2cc3045f6a1d4598fbc823e415b28a50d22cc583c3f5e0a6f0bb787bbdb0b3b059542c661663eda3850f42cc55b44339a85984b688675ef32eea8f82cf41642ba9b0598accb9e63a0b315f904896416610020ad905bc937e411f21d81056083305efd21df90ba285ce415f18f9984b6bbaa3ef331d6d40346de662ec20d117284879bbcf33096d6d9469e662b2a17391c6261e66788a09656d44821ec72322734f5ccc3164fc45ab998f238998567318b998eb685f85b611b3998b7e8791c1a8e0b470f8385a1c3b0e15d70b6b90793bb3397290f738779c3e0e09870ee38575c3dae2da518f0adca4126ac599f30c825cb0b330b3306a4917dc14e5d999869aac663333316fd0f9a824d593331e7304b9824cc4c05b199845a8b6943b8e2a630f838334c5145819984fb823bc127e096d57a467a6610020afd0f5a826d42aee0bdf0adf821fc1abada9904b6876f411fa0abb06a592d83b5331e5d04b682595cca2e2190edea14657932093506a29df1c3fde613b0b5f87d8cce31bc998ab99d29c2d7e671905b187d8c3fde4b6106a587e6c157615d50fbe830542c7a9f190f8f830c54232083b061d828ec2c76174b04658332c2d961ffb0f7d855ac160e1e1b0af9bed243f159f198ab9af46416be15894b8c87b4d4e323d6d0b5665c662ae6bb19538cc57cc3ff6174b041d85ab3763309290ac585ab414760ccb0ab58786413a22b2318f08575c3fae1f070ec38791c3f8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb33064a82314184a0a25049089d03914b0a15056ca82941646d0a5eac2984ede70a16bed052c7bb4a3bef32506a5856ac2bd6091b0bfdb2c942af61d7b05bd85d2c11960ccb0ff587c6c11f616eb052d823e42baa0cc9171285d8c9e15cb258b8985d8d3031f325867585c6c12f61f7b047c85c4c19921763601c7f497678af5250617a749613baed25a9f6b40635a4b0b23680c734968a464891212a7d49648ca3d454de2b4895f24a080f3071bc095d049f925e49292d8d524a17377812876db524b3925656272496142a0ad965128e49496c6eea9711282c8c788a1dbb0bdd87eec1a9608cb066587e6c17d60807058dac5642e8a17cf3c9a82e4dd44a1ed704c38779db44b613b19b1878bbd44b0b330b396a896626a2e14e512c20043c5217110448877e3a44b17eb55e287fabc44bbfc5775482c8c788a1dbb0bdd87eec1a9608cb066585fac3f360beb040382c6d62b217457bf49e4d43de20b931aa7858a4116a5112f412c20043c521d710bb8a0763e04b609323ff8e6043b2e17970f8385a1c158e17c72e496ff1610021e290b4c82b54724a1d710bb8bdfa43e1e6b1323ff8e6043b2e17970f8385a1c158e17c76a6266f162e361f1b55e2c352c2e961dbb0abd8c513678b08010f14855cc3dca15e50ef2821dc2bbe1f290fe782775dd8a16990ecc96ffc6c0a099f056182b65138a3c450edd8352c3b9617eb0b8d82fe43bf2f7e90fb18be83138b0afd53c28da84187e0d630676a86a42c0616290edd87bc41a96171b7bf47bb166e2e1f9b14328296b1d8b1ed504b2831942ccaecc57e62b6b15958a095f0fe7a6ca4133ddac5a87185cdc2f6ee0010edb72b17dd520b231e22876ec1a96097b69a288d8c3c5e82c58676b8d13f98b080f0f878323cc1c6e000f662c30bc3b3e9b2905af633165b4aa4c57754b5316101e1f0f3071ba913498b50e30b9bba9143b6df8c58ab9a43143b760bbb0bdd8352c2e9608cb0bf58286c100e9144c862c55cc788ab7450baa87e551e8a176306b1857cc8e5a1ffb1588ae9131e8b1ff91d508244b6e8b0afd54228580db48a1feb0ba5855ed8689fb458fcd8316c1a9608cb0edd8f115d089cb458bb19c38c3ff216d90b2874d1613ba9345862ca7fa3c68b0add6ac28fc53868b0afd5422b6563fa8b2bc5062d6f51619ee1e4f0eb7826fc2bfe0a454ca28e6042f2e16870be3a1514125e09dd3dd7615162b32096d49648ec447581994584b6b2513d28ba145181185df3928b5a1d0b4c85664125e09dd4ff46451652baa2690af9685162b32e8451ec285df3fc8b1dbb0bdd87eec10f60d4b04658332c2d960ceb0bf585c6c17d60b1b0565a41638c8b285d040061916a6460beefd22d4c8c3fddba45845c83213b48b1ed906b185fe3d48b08e52bf16a91682a6096305b1bfb4453c5b245857e875ec119616eb0afd823e43ef21db30ad98290c2b8679b4f622c32ac2d5609ab06a58232c2d961dbb0bfd875ed3089a44584a582b2c1a9616cb04fd821ed6709984585fdace13d08b1f4b5b046a1161172398574ac6211619d61eeb06a58332c3b7617fb63c2681161a8a9858e022c20043c521ec90560857c43b0217a90f90aad239f0b15ab064d972a3ef0b38ad0ad66de163d9aea8920a965e1730720a2ef3c2c2c8d0231a7858fb18da838f0b1dfb59c261e162e0e0a870f8385a1c158e17c7244898d53970b1d6d5cc262e17f8721d72f9c2c7d8c82a5b385857e855cdd91237c10ed9a76142be609d30b0185e0c12259d858ab982c2c1225ad8585b196ea39b0b17c5459487f13eb0b1e29145a855cbab0b1ee70ef387c1c130e15d70f6b8c7858b31b985852e87a8d130999858f14825dc171e17a8e4c2c56f48e598985c14287e942daa1ed56b4282c441a6e0cb7063b825dc15ee09f705fb82d7412ca16650b9b876dc18b2bed8eb42e01a42ae20b370b0787a3c129e174f0667baa1412ca080ef542c31942cca0c8f5cac87c3be50b0c01049485bc4181e0cdd054783165af5182858f14855cc3e66b4850eee82f7416fa09bb066582dec7fb9b4858f14855cde60a16e50f72827943bca0877053b85a3c3bbe163f0b9f87ca42d528085062282bf5360a9559658282c4b810b4ca31b806021617de0a45678287f3c85260c3f0f7694c8b9e0b15990aea87e6c18b60d4b04658252c2d560adb2bc785725b87209c8ed82d328c70b99b05843db10e42d96d608e582c25edf4127d5cf982c29158609b305e694a5e0521519305859e82d8c5e3a0cfce182c20043c52ccf90f69bc81419020b110b8887c4411220c91069b832dc18ee0af704fb82fdc2c021729685c855cd940a8e0505b98798c2e26157b05bd85d2c1996160704dda15e519f2bf390b4c856642e6e0ae50f6eb72e55d718e058589855cc12f6157b05bd8352c2e960ccb0bfd822ec137615f30ec582df5e9f208bce502c258c18ea6722f902c20043c52acf90ab8875c416e21771059b8583c3d1e0b8f04a785d3c199e1e010594832a5ddf216990acc8766411aa0ad5040782b953bf2b7f9480287b3470ba096304bd8352c2b561f2d3b7c640161626157304bd855ec16f60d4b0ba58332c2ff608bb04dd857cc3b164eb505be6dfe615fa58bd0589825ec2af68bf906a585d2c3b76095b0b018270c3b1a1eed05ba62fe615fa097b0abd8352c2e961dbb0f8d823ec2c0609c3521c82d7544719df98ab982dccb17a0b1304bd855ec3af60d4b0ba58232c19361dbb057d87c6c2dd60afd7f7c87bf42fa61f250f6eb47e42ec281f8e8fce07e414f2277b0f8785b4ce28181f9c95c82bf3fdf30afd0b018570c3e4a1fd2f77cc2c4c2ae6097b0abd875ec16f60d4b0ba58232c199617fb0f8d85aac14b609bb4e1cbd0e411fa0ae50ec5857cd0af215d50ee287b74132a1f0f0f8485b4c60e6693f0b1485d84c659acf990ce9477b99f31eed587c633e6127a4f62fa7cc55cc12f60d4b305482dcc127a857904298798c44edb8f99210982a3b1f30c010b7e876d4177e1fbf0b3faff64145db0f98400878a42ae6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb0403833f496c685597c949a02c3f4a0ce5057287d94179e17cf58ac88d0b6bab15a32c5ebf5232bab0801057e8560414b216590f2c83564156e0a0f0f0785ebc18de0b6f047785bbc3bfa0a4570eaf13542f3ac6d50bb0a6825b6120b237c94a5b443d9e096556a4a062419d60d4b67c2856bc3eca680ae36ac7ccd99aa1ecf062e8597412ca166f14c8a765416460ce50fb2ab5243d5e15af67c28352c19d6171b0fbda062419920bc513bd8594b99ab0ae55a6ab78542cddb4d58ad1831657db21eaf0b328a64389ab0a4504b6afd543d9ed0d50fd2831942cca15af0f578316419ba5724e86aca64413460ae50ad1859bc13ba96d14eca6fd563e928b9904b2859bc53220b2304d1a5d542ec2ee8940c465d579b2a09350fb2856bc3ebaad4967c28352c15764ca6f5aaf3554125e0bcf171785f3c3f9e080f061785cdc148a096d41aac2ac5fcb23c450eddb6e541a96b8e50ae7735563c5215735caaa25543bba0bdd067b8793c137e15ff0522ba51372ab08770b478577c167e0a457da28dc5b12ab1e29057e855cd04aa0803064985a4c3bee08cf0f6f8597c148a096d2b6f82c8d5a92ca550bd4856243b2a5cb1064d82a6c2d360d4b0ba58232c1956762f05a5825ad8089ca558400876ac175691090ba58232c17e20a9b0fa59662304ab08010f14a21542d0217110448832443b6e0a450fae825b588aa1eb76594ae1543eedc455850a82b65a44a1df8dc2ac9195260a08fd742afb564114616a364c262156148a08017dca826043e1ef439064787d7419560aab0b558352c2e9608cb0af5876ec2ff61feb062dac564788a0d0f65948293c2ada9b90fdcaf4e5412daafa4edcac76ec2f760d4b046585fac3f360beb0403ac563a72b0801057e85ad43d6a09b506808220412dae78528ef676577a8acd94f6cac335d03521ed6e6cac2bf42ae60a456f0a8200c18060893064985a4c3de61df7046782ff42ee6096d54cac7d751d2a0aff774a856643daa39250b97856ade04aeb2906a58597c123e171b3c9a7ba56adbe0b236ac2984eb1d2b1ecd7f0a95b7c1646654f769285cbdab0abd0955cc82004180216fd79c29054c123e166306a2a4c555a92d9992d2492e8dde2a38c10ed582eac2e9608cb054d85d6c10761f4b6f8a826f4ff8ef0950fa08230415ea1d817d689f5c43c1a1edf04c182ccc1472214362e07c256121afad1067a8a98cbd460c01276997a9c18c23423698a77c563efa1dcd30457bc5618020be90ede87df42c7a1dcd698aa55443ea21f410438827443c6215ad0b4f820ec2c7617950ba585b2c3bd61e1b15ce74c578a320928c98ac3004157616bb0f5d856ec1a96174b046585b2c129615ab05ad87f6c3e36159b0b558596c4e6aad491c60876f5122a17210fe887d043b5a0af50afabeb43122b08010f1487604101a1dad54a48306415920bc110097f8562b32ed250b977785612da946576b2b48542b32b6154e9287f3b6c2b5b63730abb4942e6de615fd0a8763c185ead251f4e7e857d42aa8151c928930dd0b1ea15f90a8d3341a1eeb2905277c8562b9ecb290f177485610021e297872a239537ca09810eb882dc42ee21ea90f0085c0416520ca9068787d75c82acb290527790563d9a2465640aa6e45d5b2e8150407877849ee9e815dcf2824a3502bed25040772056164616a31e22876ec1a960cab400a9aec5a032080ec00af3495ab0a080f27ba87784a27676e967f2c2d8d7eb208a31e229eb8c8e5a0bbb38b4856f42e961dcd0bad820ecc1159be58400878a59bca16810f88832443d6e1f5d659487ddc82a6c3e584b182d8d71f208a31e2291cb4177615bd7bc27379610020afd5d7285ad43d6a09b50ff787d75f3cacb290b5f7e7963d9a99e4dcf2f3495a4ca3980ccf2c351482a60b634c0c8352c17b60abb04bd8978d03ca0c593557a4d1303cb0c2f73289a8543c52ab997d72adb942e7a0a7d19b685ea36dcb338b061687fec2b22174b0438820ec47bdfae585f4a7a6375cb1e290ab9b53943e92afa54964b40a5b6520c5d06a58232c16460abb04bd82eac100ead490bd4b7595f85287a97a6487df56692ad850af97539751ca15cf775483514788a1dbb06a5ae39615764b6379a88f66c3c5da8e584eeab495dd5188e58aefbbb13e1cb0965063285995d98adac57e62afd943f9e896504cf6fd974eca0b231cc08765c2f2e08570f8385a1c3b0e0ac70be38561d1989a765f1b2b4d142b9e4b6366ac8228c2d463c4506a2bcd443b7617bb0f178352c11968038f1b2c5e75a032d58566ac8f1147f0ada24eeb2cb90c47ea9a08f6b2c200415fa15810b2c879641ab208b7050782ebc12021f010ffe822bd38caf16504b2859943d9e1eaf44b2c2775e049f165ec3287d2453220b230558835159cca0c5d0faebcd4412de22b55bc2b99941575ce65856e9f8ed72527a27055d893b5cccb0d4b0ade856ac19360b5b0fed82bec3c0e1e2956a4820342f52a949042a9c303a4cb1d970bcb87c1c2d0e0ac70be3922442c525baf0514671962b321d990f6a8e4942b560d4b04e5833ac7a959465840082bf43df2d0650b2c8796530cad865ce9287b3b30cb09650faea219416462990c432f5614c276f38504b7741971d8afd250fa485665df4a08770b478577c6e2e214549647be963ebacfa4d7d2e1e65b651cfa58400a1e9413029bc57412a7295ab0a613b79c28293b0f4b08010f14b96942d0217110f8882244192224651e4ab48943d62f8c56d22856dc128adda50591a89a571f1dda5dad28317419fa08fd049eae3e42b7a75acdad2f5614c276f3855c94796963c5292a512328f515a44a92c96814b6ca41a9608cb0591a1e64114616a31e228772c19560ceb04cd87e6c3e76097b04b582fac100e0d07062e82eec10f6ad490ba585b2c2f5216fb0565aa8944e6a8aa50aeaa1ea42f2af429057cb2d13154b0d15240591cb4177a1f7cc952c200415fa1eb504da857f5914a1d9f6852a729673021d970fcb87c1c130e0b270f338335c2cce16d362e08300455fe) (ReplayFast.packedGroup 6 0xf4c90fbe82ef55b0a2b9ae326c200415fafd0d055a85ad43d6a09b50abb85e3c14de15bf063f83404110215fd065faca342f3a0c5d44fa85d85421a0c1573289b5c42e0e0a870ac387c1c2d0e1d8704138335c2f8e0bd7042b8c78473026da34ccc833943eca1d9f05af828542c2a1e150ff7a6065eb0a0d4b065582aec3efa163d757a824a5fa1a0be90ac4ab3442ad20ac90fd8bb3438f1b08010f14aba342d020b110b88822441a6e0977057b82fdc16ee0a457e8687ccd5faa2465047e833f42c7afd0d060887844dae2170705438561c3e0e16870ec38791c164e1ea70ff385f1c154e17e7042b8b6947302ee8d049a833943b6ec4550f5ba06343eee0b3d742a60637fa1a0ced6e84833442eeaa00cf746ff4345239ae8d8522bf1d5651ada8d040782595e872e68d865585aac1a9608cb0edd875ec6289da8dfe86abe943e661f370f978303c1a5ea034d946ff4342aee1d8f0bc7856fc18feec34c146c2235e919fc8d8acc827542e6e0a2f0f6787f3c125e09cf597a7d237ee1abf0d0522b623414b20cb70b0787ebc14deafa504e7762376baa988d840082bf5fa1ab0350b2c879641ab208b7055b8283c3c1e0baf0637bfc3616ded90cdf86c59742e6e080f0f67830bd9e1b0a450ad1bde63ee1b1d6f04df9ce4d721a092ef386c24a42dfafd0d04c189dbc19a609430b4a8262c196a16bd1d3062c37fa1ab304f986c5bf43ae60a137e868260c3fc60cd30ef9996a3fa1b16fd0eb98320c15060a0b04fb85d3c11de093f0bdf87bfc3ffe096d0522acbd526d2ccb540cc6e4362cbad334ec86c5bbdc219990d8fceac0d3d21beed9063292244191e445f22916c4361196d028e886c55a41a12cf70f086c77f5c3a9a10d8f14b003417d20d297a0685afd601ae65136b8830443c2217070ac3bed443e0e1d8704138215c7302680b061a87d9416be1d950ac48575410b60c5b052d85d2c11960ccb05e585f6c2d560b7b056487bc446c61fef052887d45a2120c2cfa06f8035cca26d71060887844d01630790b8382a1df6a209350f8385a1c3c8e1ee70ff385f9d92a1b00d8ede82f44965a6f72f006d635c7301a00d8b66834b3801bbff50ecf83395f7a1bff586629b5c43c22170705438561c3e0e16870ec385d1c3dce1fe7068b8335c2fce0bd7042b8c7847302680b0fb282d7d6bea16bf41fa96ea416c6981906a5a87d5d5e983f58fcd8296c2cb60d4b066585b2c2ff6340105bd856ecde15b5f58bba833b5486a0d4d055e85a24b62d85f584bd855ec1a96174b048d85fec3e3608fb2785627d79b2a0935067287d943b3ebef505af687d61956171b0fbd8594c9f15bef5c8a485afd15ea0b237d7296ea416c6981906a5832ac2e361f9b0fbd8594dd5ea161527c5857c412f21fc4f57ac78a42f52f58519b662bd6c66a24214c0c6cbd610020afd0b4c87a64133215990ecc8235415aa1ed569ba85ad43d6a09b50abb8763c2f1e0bdf0adf85efc18fe0d010440857f4185e39251a0082eac1a9608cb0ee5824ac2e3608db05ed825ec3ef60d1b0f9982b95aeeab3750b5f8568c3b1a33011b80875f58c8a0c2cebbac7ccc15cab3750ad1876342e26179d0fce820257db2fa450ecf85d8c15b2165366c26cdd74aea0cbee9bae8dd586ea1e8f1a6668dd6129e34cce1baff5d4199e34ccfebacd33410021e290ab8875c42ee20b370ba78203c3e660ae562ba822354aeb0d1166ca715d6109e6d93581a87e742f3a097d5f6c87c3d74ea1761040885844f92683910b838221c150e1587068787c1c190e16870ec3835158d820ac704138335c106e0c9705eba19d5660a0a4ec33ac7b35548a0b12dd3ad8d54158e1f070aeb8818594eb1d730f8d823ec138a1dc50aec82e4c2ca6307306858828bf8eb0c010b7e82ad42b6a1db505c785f7c177e1fbf0b3f8d33528ebabb50bcebe1d5996ae8750f5f7e1d62cbadb09051785d853071e875855f833b5e0eaebb505177c1d63e92db2968148259525920b231e2285a8d5a9208cb06a5835341776087b3be382eac18b60cab0ba585b2c19ca1f654cc282a6c15960b9f0baf89cd4cae5ebb58688a5e13576b83b557d2ac0d4145e0d11055f74ed62dfa1d730f498264c2b269334c1daeaad41646afa5581a8f114114616a30edd85eecb3c60d4b0465826f42fd61f9b055d82eac17d60807067e92d8d0ab2163d4fa4b46d55d6ac2c90bbb746d61802092905a0859a42d9e0c0f77a082b9483c6f2850b32ac5635d6b0c010b7eadad42b6ad8f8db5af9ad43e5e0d2f761a79ad62dfa1d730572baad43d2609930ac98202d4669eab5e7a4bb0d3556bd3356d94bbaa3156b16770ac785f7c1a7e08bf57d2820bc15cae4b5581a820fdd96a0b2377547b2d613ba8cb5665ac91947b358cb5851f83164c276bd690f9aa12d3c96b1761728483444107d84b58b7e87b9c3bce1f0704c38765c3daec998e45ac21bc3ede0cef04f7aacd55f4a09cf062c82b9548b20b230ad1879bc13ba8f350632956543b5d8f358ab9b6164788a1dbb0bdd9678c1a9608cb0fcd82aec17560807067ea4d244ab9ab358bb0abe95ca1209cf0688879bba66b088d44c264cd615cac235519ae84d5606a177f28ef8277416463c450abc8228c2d461673349f876ec2f760cd704eb8352c11961f070ec382aec175617070ee38571d0ab2ea453c2785bfd06521e5f6dca8277b426b0c016d84a68259912177f05918228c2d461dbb0bdd9678c13ba57c706a58232c137a693f066b87b5c13ae0abb05d587c1c130e1d8742ac8779c2b8e16ff0b14a26a419da0d210466708d62ec2db094d0485dfc164609dd2cc97b0d7e06a0a455aea832fc3e66afd50bb0b20d5da920c2ed21ac24a419da177524c9835342d9a5b17069687ba42d11c83585728277489c1f035c81aac0d6111a15a344c2640d6148a1f33501af9f555faaafa50b1782b94a3be0b2325b1b34935fab9d950fd2824d41a6a0ce5057287d95d6a9e7d58bb0a6824788aafa5045185a8c16461dbb0bdd8352c119617eb0fcd82aec1756))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178706138351c122eef6cda4eff4342ec27c930fbcb65442e0e0b3904af87c1c1666445f4b048795c19ae0835628e7c27611f616532a9a742763c520afd0ab9bf43417ba17dd04f9833dc3c9e1d6f04bf875b5050a179d75ccafb6410bed91d0bb09f24c2e0e0a870ac387c1c2d0e1d8704738795c19ae08370be382f5c10ae31e1628e8337df43ad9510fbf833ad810adb0506a58287c2bd61dbb06a2833e42c060ac316ecb9c34193dc51d8494bf4350b321e49688676477fa1a87857fd498d54158e16c70f638271c2b8e1f07064385a1c130e1d870ee38225c2bae1e370bc38309c1a8e091706ab8275c63c2bc1d7d0e87dfddedac085050f7e87615fa1ecd7e0e82b65fc8a34250af0b516419d616eb06a58232c3fb61d7b4418ae8242e25fc1db5ce8287b783b09297e86a1664798263d4d60efc9b5fa1aca6d5ff6831942ccab81d59ba8767c16be1d6d78acb6233703b901d4f36baab4f926881d0427b3bb3103b1d6d0ad1ac0d42f3aad6cc80eff43416ee17b70edb875b5e2b2b034dff6c20043c5216fd0eb9bf435fdda16810b8887c4411220c910ed485ca415520b777556b99b4db261d6d581a85d842c227c930bce85c1c110e0a870ac3bae657db21f07064385a1c3b0e1db705638209c3d4e08e7066b820dc192e17c7055382f5c10aefad918f087add161a1f777aac8ae6c2b16090b0fa985a5414e61fc304c1b9c341286174338457fbb7cdda1fdf065f8213dd55a7c936776c25b5fa1aa035519485e7416463b1cf376c200415fafd0d0eb68568db11a179d0fcea75b42d6a1eb504da8763c2bbe0d010afebae657db21d9f45b6a1e15ff526355056385b1c3d8e1f07064385a1c3b8e086705b38225c2bae1e370bc38309c1a8e09170fa2b5db42d7e633511f0bbdb43fde1f631b8082854ce46157b0aea831442e9685f5069582023dedb09290509831f5fa1a0d455796b9ca3aedb1ecd7d2282b65fd9a17d504a2918fc3e3e0b5f0aca85ce48942fd4505bc62db62ec23301046d82b6c1a9608cb4c0c875ecc66a17130b5f85d8df4899d6dd6b685a3d4c11ad6d8400878a5fa1aeaad0bb085844f926e5090b838221c150e15870eb885dc42e020ca97b6c87c1c190e16870ec3bf8b41a1e0ac704138335c106e0c9705eb8215d16199e6dfe868316538da1fdf0b32875b5311a099f0bceafb63ccdb0d4504a287addf18a15b6fd36c34d410b217997d568784568b1aa6d8eb6a0a3394db166f0eb6be0b3e4db1e290ab98777417ba1d6f04df877fd38da097f0eb6891943ef99c6d8688beab3d8db0c010b7e82ad42b6a1db504bb82e3c18de1ddf0edf829fc2cfea86d0acc82754145eebb54f166a1b7fa1a0a4504b6a51d3e0db09a348366c1b61a220ae57616641b610021e5d7422bb115648a884504658572413921f79047c8201c178215a1522287603af5b0c010b7e8296416b21f59065b85adc2c1e090f0fd7829bc3ede09ef7b56b3ab4111aa3ad04d1b9e651f31a3add22c82c8c788a1dbb0bdd87eec1a9608cb066585fac2e361f9b055d82fac100e0b1b04b6b22d5ed9a179d04e7bf4356f320c5950d6b1ab47b36156f0bba8ab3c7beae7cd04d7686b6195e0d455f569ec8c2addbead84948334448a28ea90fd48bd839d5b1e6f0ad1a9163ed5b1fa504b6b22d415ca09cf0f2eae5338d5b0ced79c2855bbf55bfd0d0446a7653b55b083f45cca98b3d55b0a4505ae820043c52fd0d599682c442e220891063b825dc15ee0bf705bb875b5e91acd255656e1e1412520a13063ebf43418b2bed931aabfea43b6e0ac70b6387b1d88aa1f07064385a1c3d6e1dc7044b8575c3c6e17870613830dc1a8e0ae7048b835159b5231e15396abcb615dae5d905a885c249b5a0bad0598beaa42ad1a72d8494875cdfa1aa0451701a5e05170a6e1d0ab4877cc3f7a1f1920006ccb610021e297e86a78b55c5a1d710bb882cdc3d1e094f066785c0416520ca904279b64c3adacb854c86bd2341562e90d062cafb64c6aa1f0f056387c1c2baefe2d0f6682c4c12f6157b06a585d2c2ff6ca750f0aa61a3fc5bfd0d05278919553b19e2d855f875b5f8e9ae2dfb1687ccd1c5b096d7b667d8b74c5afa2d0abf875b42b46c068d316c20fc3adacb8560e67e8b7f85afd0d0bbb85dfc2c5e0c5904b6bbaa416467e22d916c75b53219d22d8ab8834dc3c1e178f062782915f85b1d6d7284b62342b1af798f616c2235485ab42d04b6a1f35c859b42dfe86857741a9ebd44f216fe0b5b059a42dfe8685e3c2b7e9d94fc16c22dc175e95d4ec16c24a5fa1ae02d0ab8859a41a6e098f7b668f58c6c96b5ccf016ff4353b2a0af704a7858fded9a0a450697bbaa416463c45062c876ec1a960abb5eb4b1f33cf9b0a150f78bbb338f9b6491047f61f3612521d737e8687e143e6ab5cd4eca857743fba0c3d051e82bdc129e0b6f0b1f831a417e6f6cd775482c8c1a8a161f46e6bce1411fd8dcdfe8687b34b00db5cd849485bf43ae6fd0d0ab8859a41a6e1e0f04c78353ded9a3d6305638571c3e0e1d870ecb8575c13ae39813a099befb839bbecd6786820fbfd9b1ef95bf46fb36111a0a456766a2ad3dd9b166558aca3b339d9b2d0f775463b362e8af7e8fb66c78a412521d737e8687d24148a09655ca685f94102a16770ac7821bc17be17df045f87fcd156a8b996814a4b25b6523c450bce83174107e08cb06a582c8c114616a305dd821ec2f960bab04b582fac10361d9b062d8576c18760cbb0f5d875ec100e0d070655833ad5a92174b0b6585ea42df60acb139a82ac56c9a0ccd7a14828fc19da177559a69b5c4c2769d5176ca87b9c3e0e1d974cccaad342fde2451045a834d50969ab4dc552b2d142ec6bac9057c6cd361426fd0d0b838221c2b0e1f0706438761c3dce0cd70fd38235c10ae499306a6a66642bea1e0d0ede87ab542321fe304e882e142e3db94d8f14a0a358c9aafa56814b6ca4788a0c5d046582c8c11460bbb05d58576c18761ebb0403ab5242e9617a90badad934199a1dbd30456d9370f52) (ReplayFast.packedGroup 5 0x1e9b06a58232c19960abb061d87d6dbe29a53db2e4820038a7b08017e868568c12ca0b7f591e87d74dae21e11060882cd417aa0c35067287d942e0e088705438561c2cbe1edf0f838321c2d0e1d87276487a9c11ae0aa7042bbe8f559a20be932e48e303f47b16fd7e8687ec4176276b50f028780c2df2f30d25566c8f7fa1a15a305bfaf424dae1a23dfe8682bfc2b460b7f04d1ac0f41a226d710f0885c1c150e15870f8385a1c3b0e17470f7387f9c1a2e0cd70bf382f5c10ae31e1148ebf43419ca0add5afa6c0f7fa1aafd554ca85e751991a03dfdae8291412dafc8d5536b0374156297dd067b8793c137e3ac10497ac4343d7597dd8400878a5fa1ab1dd064085a042e221f110448832443b520d37057b82fdc2e6e0b7763c685e7412cae66d5eeea452513b9bdddfe869b5c43c22170705438561c3e0e16870ec385d1c3dce1fe7068b8335c2fce0bd7042b8c78473026da30672ad7d513bb1f7761f296ea363bb1f334baeb07743b1e15df6bae707775dba168f0fe7a4b2412ca0d4b0fcd8dc5b5dbbc78d0bceb1b75f5ba1761736eb9a35feb1e6ddfb668d43d9911c6dd8667bdb343e5dfadd8400878a5fa1ad8dd0eb882dc42ee2094f0f0085c0416520ca904078213c18ba09657d56824d419ca1f6548a487c3c191e0a4f1232a53753722d4d8ca6eff43416463c450b51b7665b72acfe53ff476377fa1af6cd0b17834bdf55afa6d0fd2824d419ca1f6505e7a0d542f9dc0dd840082bf5fa1a15810b2c879641ab208b705078783c175e1d6f7f8675d77ed9a0c2ecbaec55c41a6e098f06a7bdb34181dfb5d8600824a43e92c95d0478833c42cd20d370f078263c1a9e16cf0522bf43418b2995d0f36855b43ada164f06278344415ca09dd0be482b1c138e15c70f838261c3b0e1d970aeb8779c13aeb9a8ccaeecbd43e66a45d6916725763ae61f330572bf17410160bf7066785bbc2e7e0c7f0eff8291418b2096d597ab4ed42f3ab65d422e85dfb6cbb088d0688bbaa416463c452be3876ec19ae09d706a587c1c3b0e0abb0b838771c2b8e57e33c278797c13be51ad6dcab74a48d4dfc5d85588316570ba15dd057b8253c16de163f0adf8291412dab2f5622ea917613bab06ce22ec55fd08bbeaad0bb0b6c2370bb9c6d057ebf434148aac1d0f4c8266411aa0ad50f6a9b64d3f3a0a030f3b8577c137eb3750eb6acbd33f3b0801057eb42758f3a16590f2c822dc141e0baf05bc9aaf47249c79d8400878a5fa1a899d0b8887c4411220c910ed482ddc3ada82850bcebae657db21db7622a87adc1a8aacad0b0882044f926c6c10b838221c150e15870f838321c2d0e1d8705638209c19ae0837064b82f5d161a1f777aacae3e3133b096d0f14855cdfa1ad3750af2877942d1e08f30fefa0a15645a179d75ccafb64133efa9d432282b64684a36a10af08358c11f2435d784e7ea76187ec0856d8282fbde13a174b0575ad2750f0affa931aa82b1c2d8e1ec70f838321c2d0e1dc7044b8575c3c6e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16e5063b87a3c2f5e086f05ef878fc3e7eac7d6d56825b524fac47d0b72831dc3d1e17af043782f7c3c7e1f3f55d48268d8399927de23e85b9418ee1e8f0bd782f7c3c7e1f3f6d948268ded99ac7de23e85b9418ee17af043785f7c3c7e1f3f04b6acbd388fba07d052c832dc2c1e1faf053785dbc3dde0a456bd68e494175608cb0bdd8f115b0b1a07d8600824a51b7a164104a082c4412d20b37055b829dc2aee16f70bfb87fdc148a8bbd0bb0baef41a221f370acc82595e0da8e2cf5dec5ddc3adab2f5728462ef63e66096d597abdb343e6e0ae57556b36f416463c450edd8352c15765e2b7e86a0b139b7b088d56ac636f76b7a0bbf76366d6f615fa1573501e8200c18061f1304498324c2d2616f30f79877dc119e0acf05ff82ff42ee60a457e86a82f42d321e9904cc8566411aa0ad50f6a8e4942e5e15ab0ed582eac1a96174b0465824ac19d6171b0f9582a6c3e96f4bd0bb0b42f41a227c9305bf85c1c150e2e2f0eb6a38243e0e16870bce8795c19ae17c705eb91c9463c2eb99628e87b7be97b08017e8687ccc15cafaad05bf875b5e212179d0fcebc2f41646bed90b2f945b4a9ca08f8f85eff4342f3a4254e85ec5cbc1a2215a305bf682f63e5a096d2b6f82c8d447a1ecd79c29054c123e166306a2aecf42e5ec73d0bb08344419ba67f2e39eff43415ca1edd66926ecf6fca2c53d7e868568c12ca0b7f0faebe9b5532a0ce50fb29b59c2cbe1edf529e8e3043b7a158922ea8326c2d36) (ReplayFast.packedGroup 0 0x291588fa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 79, 86, 97, 106, 110, 113, 128, 145, 168, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h79, h86, h97, h106, h110, h113, h128, h145, h168, h193, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b43 b48 b53 b55 b56 b64 b72 b84 b96 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6ee036e86b70337604dc00dd0fae0daee015c1e5d0dce02cec3338133a0a9dc1638383a1ffc0ffd81ff06ff417fb01fe0efe837f017f619fc09fd00fef0f7e077e81bf077b60dec09ed0d760576e1cec076d0db601b6c35f815fa1a6dc10d805fa1bac0bad80eb076b40b5b03560656802b073f60cfc1e2d0d16f808b070b41858105b05e601e6867307b37027e047e83d302d361d4c194d04a6e0e4c064d0d260126c3898189a044d8213001343f181f1b03c60dc680e3787630163433183d1b03460d4682a36028c048d0446007ec01183e1a1f7dc3618161a030c0d0d8143078341c1b03060d068283008361c0c040d0006fc3fe81fea07f403f5877d037d40be813eb83df007d43de815eb017a067a823d7007a07ba81dd06dd60d7405750cbac12e802ea1e740e75819d069d414ebc04e838ea0874007587ed03ed40f6b03be0dbe876d02df605b419b504dae01b41eb5075a035ac3568156a02b5872d032d406f8096b045a005a87cd7c3af81e6a07341b35835f02cd406683a6b834d024d402683c6b031a051a808d7061a021a820d000d61fd40fd502bec32f80faa1bd40bd58775037540babc33a813aa01d41ed583b506b5415ab016a066a8135025f6017c08d5006ae1f5407550daa0f3ec16a806aa1d5581550255402a81cab073e0d2a82957f0e2a062a81150215600540f950dca01cae067c05950cca04cac34f83d2a0e95c1528052a0a7c1c95832501254012b0f8a013e86c50245601140e15030af0e3e0d0a8085070560c7c047d020ac1028002a1fe40fe581f906f9417cb80f9077941bc80bcb04f200f283b9606e40ae50172043ec39c819ca04e5f00720fb283d901d96007c1fbd0db205b2e03641d6506b202b2c32c812ca0165c3cc81cca06641a6583ef0099438cb06320432801907e960fa407a50dd2f05d201d283690169619a409a50652c0948014a1f24072586c9074941a4b81490249402483c4b071203128689607bc0a250dde0112c1848084a0fc5f81f102ef43788178b0ee206e281710671704e200e283b101b160ac402c50662e04c408c50fa207a2c0e88368a03458751035140a88328b04a200a2839178191069140488388b07c203c286e16038403bd06c202c2c3308130a0185c0d08350a02841c85812102214010b0f82038286c102c1603040d050482f8041078143b78040b0e0202028201000170ffc06de86fe016f603f81df906fce05f819f904fc0f7cc1df00df219bd86be026f405f0037b067c047c803e787de03de436f006f30ebc06bc87af60ebc057904bc043cc00f03f720bb9c0770337209b801b987ae03ae40d73055c015c832e002e61f380f39039cff0d9c059c80ce074e60d380539049c009ce1e380e39031c0d1cc147004721c39c1870087207d81bd982f60776433b304ec00ec87b601b661ad80ad9016cf0e6c026c803607d660f58075905acc06b03ab21958015987960696414b38096071640d7810b3002c0fcc83e6607981b9905cc01ccc3b301b320599f0ccc00cc87a603a661a980a99004c0f8ce0f1807190d8c018cc35783a320d19c123002320abc0e198186068641433010c0e0c80af072f60cbc0419040cf000c0ff483fa01fa61be80be901f4c3bd01bd205e819e9812f07ba41dd386ba02ba405d039d30474007487da60f681b6901b40eb4c1ad00ad21969f825a005a43cd01cd303340534809a071a70434003487ea03ea607a81ba905d4e03a81da904d400d4c0d50155202a9872a032a4095001530f94039486ca782ca00ca41a50125300940f14818a61a280a2901140e14c1850085208bdc1050005200bc1fc983f201f24379305e401e487720372605c819c904e4f807207b241d900d930d64016487320332702640464803207d260f4807490da4e0b48034906a40524c049018921f3d821203e24371007130ec406c486627826203cf41d100d130144039e86cf60b3c008907840584c06103a120d09c0a101212033c1d3d834f038240c130d0405048082070260c0804090004fe0ff007f10df805f8c07e03be20df005f1c13e003e21ef00ef182bc00bc419e3814f03dc40ee036e305b8049e865c6097000710fd8009ec176007621e3de0e3c063d0d1e0358c056039620a3d808f002c43e600a6304980098838c703180518870c030c6043008310018c3fa01fa207d01bd182f400f443ba3e0dd005d10ce800e8c1da00da21ad00ad1c05a019a204d008d183d401d4436a382d400d443aa00aa30ca804a8809461c500b9101c80ec8c0b2033220991e01901e9103480648c09201122009187c4070f418781e23021e0388820f70d88058880c4074460d1005110488c3c200c221a1002118704030440823f0408000887f803f8607e01be105f001f0e0de005e107700370c35c015c202e1c0ec036c203601d618158025841cc3001e0d308298009860c60086107d0f03d00dd082e800e861da00da102d0c334003421ea006a182a807284194381280228401403e430d90059080c861fdc1d2107ee0490c02403c420621f0d10051080880108600201fc107e003e0e1bc00bc101e003eec37b803820bddc358007ba1cc00cc183d001d0416830eee06a081500250601401e410720f03200d208290009061c40044103c0c3700170203801d8183600160433038260006043d001d0303400d8082c061e000e0105000100c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf6f048f836fc1cbe0b3f06ef83814282a145505cf836641dc21791021f843e439f20a1105588135c1e2e0fb7059c8668228ab04290de483ed4095a0a1104d483d241a4a0b25021f83f7c1de60b6505d9811e413160977054b834ba212b0ebf071f82afc17be0f6f048f834fc1b7e0e5f059f8377c1c0a1b650df2850561c4a09a5075282e7c24ca0fde8df2c280438ca043f048a83bcc1df21d1106bb82ddc1d020f17054b8364409ae0b370bb2c5dc415611b65850083b8419c20b9f074086f2434720fb50508812b224cb0a7107a447196085210f90e7c828441a5a09a90ed284e961a4a0f488ed2c28f4133a0fd30599824941b8a0ee5077c835dc1e2e04d7049782ac41c6a0b8a8d92c10041aa212248e92c3e2c1d8e0bc7023582dac11ce0fa70bd444896090214a902568110416611025821483e2c1cfa097d092444f16085209830241825f41e520a5b072d8256c08d60e6b06b583c9c134e0b8707138134c26420b4302168378c15460d6c8f22c260c308a0aa30ac2835b43ad20e5a8c22c260c1c860de3051382fcc1cd60a1702554561613060aa30251859e42d0b04ab07c382dac122d1c8584c18361c084e12a906b647c160802042904c183e2c09060e8304fe837f412da0f4b07898134c134e0da70235839ac14b60ffb074382f9c1e520f2d0756825940986094107da83c7414551cf98256829a4093a0fb4887cc3e541d2a0dc48bbcc100409020ed10588825e4095a0e9505a0829a22cf3042904be810b41e520ce906b6461e613060ae304f18390c084e0a270713811ac1cd60d6b07638269c170e0ae707c58134c1e260f4b04fe8120c085a0a830786835b22a73040106a8852a4090204610598468e6162e0497078b82a5c1cee0b77023c83d541df11bd985e583d2a27b30ec705e3811ac16d60fa70ff447b663c3204d28b6cc128c09551ad9874a829a225b3040102148260c1f160a5b04ed8101c1b0e042704738786409a60da707358136c1ff60e870d4c83d2c1cfa04830741826b41bfa0a8d026183ca412ca0a69024e85a6616820fb48d4cc10040852098304fe82a0c09060ced0786825f415460f29050a83ba4164209f48f0cc260c1f160b4307898390c1e960aa304fe833b23fd30f0706c38109c159a1aa88ef4c100413060ae304f18390c084e09270235823ac1c360f6b0498834c41b020ba1024044da613fa04828eb4c39ac170d1569821483e2c275209fd06fe83ca414b60b5b0235823ac134e09e70bd4c134c1e260f4a89d4c120c165a0a2d0269823b43d53182904d345aa6142a04aa8d54c6ca4130512a985518390a3953042107b6452a60802042906a882d4427e117298551827d236530f6d026982a8c16860e428c94c10a41d060da904e4458a608520f8b052d8239c3ee20f288c14c11ac1b0d10298d4882f223f930a75026645f26120a09c48de4c2f74269113c98ed8825aa3b930bdd0f7883a0c08fa1789054145b2617ba11888d64c28041c1e0d0f078b8265c162e0d37076b847041d011349821483e2c3de20e830541811f42c930dfd04fe849261e520f4b05ad823ac13cd10498794858041c4d1789821483e2c14b608e70ac4c73c41e5119898a5085dc22313042907c583eac12d6046b06b583b1c12b60ae70f7883a0c15061309897883ca23a130499074c82aa232130f290738827223c130a97021b4582608020bdd04e483b241ae20a090240440261d920d6b05cd45fc614ea04bd026644fc61e520e110240457c614020ae107b083a023de30bdd053e83a0a35e30911024044bc608fa1cf185fe83d2a29e30bdd0741463c61e52047104e447dc61afa0f4a8bb8c28a4153209990554475c612ea0b9107d6465c6085209a706d3811ac1cd60a5b026d856c41e520491053447ec61de60a248bd8c390c37630f4b0713876c61ad60ae68ad8c10a412320d19079447ac61e5216b18b908296a35631f3105d344ac632c20afa8e58c120c29630dfd0794462c6262204268858c5784178d1f3186b582d9a2e630d5d072e46cc61f4e0b6b05e3474c61ad60dc68a98c4b843e811931822b8273c3e811e3186a1858c6089611e105c58362c156608f30565440c61fae0937078b8115c155e04af0d0845746124e08eb07b54474615560a528f68c265c135e11e08d68c360c1f2e10d10a68c115c139e0d428868c112c162e0e970e8883c5c132e08f30497826bc15960ab305c5469461f920af1074047146252204d28a28c350c23c20b4d069182e2a2f23149107eb824dc1e2e04570557812bc23c20ef306c546a461e120aa88948c11ac134d1c918b90825ea29230a89059e82f2221230e1d0528836c22e230d6b05d382b4a2623046b076347446162e0e97078b8265c125e09af0d08c47841b15121188f082e2a38230983055d8109c1c860ea304bc45f861f420a61024044f8616aa1de184fd8578616d60fa705694478608960bab06d582b2a35c304d905c244b863e020ece8e70c3c5c09ad14e186a186386132e0ece8870c100c14311f6187408350c1f2e045704e7475861e2e04ce8ab0c3c541551196182358109a22c30eb904dc82a4c1d211a618500828a4099e0ecf04e783c5c132e0457026b83f5c1e6e0f970c904668614520d3706bb82aa41e2a0cf88950c122417911ca18b908109a29430f17069b462861d260f528850c10742b011f2187d585c8608d609a7056944c8613060ce307718390a32430bc907e483a041ee20d910554827a415611421821483e2c1d7a09bd024145f0608520f8b06a582d2c1e5115c186d886304099911c18514836c41362045104e882aa2398309b107a6863061dae10c184cb8343a3e830d8307f182f8c1a851341858b83a5c1e2e0997026b83f5c1e6e0bc907e4828a41b6209b10734827a41551178186f682a4c1da51381870e839d4099915818500828a413620db105e8810c4172204510a40c3a0415520e970f80c265c1e6d17018200810a4147e093f025f812041e52096b0b00c35ac12b51a018200810a41f560a5b024083dfc1e51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c8506a882d44295204a30216812041e520b31025582e0435b11c7b86a1851ee23c21f628c3dc260c39360f3f0c5d83b1c178e1d25023582dac1a760fa7079c8134c17be0b43020a8704231770429082d82f7c22760e2906fe82b442ad217630241444ee0852098307c584f141dfa09fd08128736c08d60a5b069d82aec11ce0f29079c87c141e96096506bc86b4c1d460e428e6dc260c1f1609a7026982d0c1e260e4307a583a8c19ce0ee7073582dac1d760b87059d849cc1e72096d06bc4416e084e0a270713811ac1cd60d6b04d38376c140e0b8704ad82b9c2537141b02694726e1cf21aeb02138289c1c4e046b0735835ac1d8e09a706ed8281c170e095b05738134c1e7e141b82008260c1f160f1307a5827f4353204830b3c82a8c3d2511eb881982a0c13fa1bfc8d75c2afc1c7e0f3f0bb8834f41402042904c187a2c08d6041b052d8276c080e0d8704738105c24560bc70e9282dac13fa0fa7026982d0c3c320e4307918128c095608e905f283b44087e09c1099582ac41b220e81074b87b4435a1132b86c18135c1dae0f1704cb8133c155e0b2f0f18448ae08520a2907c585d2c1ad20dfd05548120c3b460f91073e823a415620f4b026b83b5c09560f1704cb83ecc155e0b2f0d0845d2e08520a2904c183e2c278a0f29077e827f41d52097d07a582aa43e0a0965078a84b6435a60a11072182ac41e4604d7078b875ca3d170a010214828a413060d8307c583b1c1e4e09a7026982d0c1e260e43079182a8c38e60efd04fe837f41e9609e7047582d6c1e520ea9055483c543ae60f17026b8383c125e0ab10b6e836441d020a0d074482d3414320db7054b82b3c1aea0d428eb9c2804162e09b7050c83a242aea1a7386c883a0224e71a2d08e1471ce08520f8b024184f1415061d630216823a41ada1e4505c38430c1e951eb384c183e2c172a15b1052d8396c12b60b5b0235839ac1ad608eb04d38285c1c4e09e7079f8134c1e260b1307a58390c13fa16d88819c3b1c3ea60e828be9c28041b061381026683d341a860975070683a022da70f17052746b4e13060b4307a18534e09a60a2b0f518369a3ea7098307c582a9c134e04d305a18724a32a70cf306a14454e1ada08f50c094594e1b06044b070782c3c1e2e0b97026782abc1e5e0d4309c9c2b2c23c20b7306c54664e11da0d6d0f49c248413e916938a9c877a2352709e305718390a39270bcb07494524e1402044b058b8293c155e0e810565828341d120f73076e4444e089604cf076783c5c132e092f04d78404a30270a7505a64404e23c20acb07b98362a37c70d8302258354c08260fa307318118c13f20e8b024a8738e1d660aca8a71c29442ec918e385c5836cc1a851f6386798362a2ec70e7d096c84a443ac7098307c58134c278a0b4302168390c355204a305c383e1c1cd60b6b06738245c2d520f4a8ed1c3e2c09060e7d0d4c83d2a3d470e6b05f345a8e1c360ec70498834442ad114a387be824aa3147040104c1829a4135a0a9d06e185a623a470a8304fe837f43785112386d383e9c1cd60b6b056382f1c16fa04828c11c2c841dd1102387838361c159a08ec8de1c269c2e86046b0b144570e1e2e0df68ce1c2a5c1d6d11c38d5482b4a3d87132107058395415a512c384c18344c23fa0ed28c61c56c4150510c387358339a3e870d81054845d0e134e0fa7023582dac14b60bc70ad883a0a3c871443054183a0c12fa0e7d0ac14510e13060ec705e3811ac16d6042707d385c0c1c85158382148260c1f16178902358269c2e060e430713835ac12b60ae70ac445c0e13c60b1307a944c0e1cfa0f13074186cc41ea51103871a85dc415161a0389ea834da2407098304fe812ac13460cec8801c35542d6215b08bfec262408491bfd8e9284ff615060e8306fe8409233fb0f910554447f61e860a2a8f7ec34ec15760f3904bc44bf6140214dd0e3e833cc3a220e8106c8879f41e2e04d7049782ac41c6a0d8a8f3ec34dc155e177108f08627238fb0a0106c1854f41e2e0b17069b8133c155e0e810bb88350c23c20d91056c82ac42aea0ad7076b83394152e099704bb82cbc267b0a79049182e2a2a7b0a01026b824bc2dba0e8106c882ac41c6a0ad50bb88362c166e0f37077982a5c132e047705bb838bc1d9e11ec8b6ec3a5c1f2e0997022b879b229bb0fd5021a81354154a0a010c4e86e741e2e04d7049782ac41b220e81024b83e5c152e0457023b82ddc1c5e09cf08f646e7614020b1707db835dc099e0a2f07408364415620ed704cb82cbc23d9189d85008103419e61a1d078b82c5c1d020d91055882dd41dae10c105a646876140204d70707824bc15620b4d0245836441d020b9d024b83d74152e0e4e88f6c360c08960d5306a182ce439db09f9052982aac1b66048a8fb6c3a042edb0b17074b83e5c1e2e0997022b824bc3cdb09af04e785cb234db0a01071f82afc1d7e0f6f048f834fc1b7e0e5f059f82d8419c20e81058b83a5c1f2e0f1704cb8115c125e09af04e7834f42e5b0d8302258744423c20cf307b982e2c3c5b0d430b16c2acc15951a2d82008280408520a2904c18360c08961d25074187c1413ba08e7067382b9c1dce09e70235839ac1ad60b6b04758386c13360f5b05fd82a1c128e0b4704d38119c14360ebb06bd825ac1c8e0e27059d82d6c09a60d1d099083ca412260b43054983c4c1d520e43079c83c8c1d4604a30d9285de413820e0106e08134414421035072c8369408220e13055f82f7c123e0d3f06df82cfc1bbe14150702852d43eea0ee1067082e7c1d021bc90e8883ed41de604ad021f826a427491f758aba83c5c09ae092f0a9a84ad22aeb0a2902258354c1a6e09b707db835dc145e0aaf055485dc423c20f150558828641dae098904cb82ce4165e09f908e88362a256b04d7073b850d2296b0a0105088364439f20e81087c874441de6043e8a9ac360c1f720ab1071a85dc417160f37059185382286b0a7906ea82ac2206b0d8302258425414261dd489eac3c5c125d1dd5871f82afc17be) (ReplayFast.packedGroup 6 0x4b307908377412c12551820082f641f820d8d1b2886f24126604a49b28c12cc164a0a3c9d28c10041e3a04b304928261412e60a6905d183f341c420f6c9828c2c44135a0db50c514be460802042904c183e2c149609fd0e5082b4c090609a706d382e9c1f4e0fbd04be811ac1cd60d6b05b58296c13b60e3b069d83eec080e0d8707338105c19d60a3b025d829ec11f60e8706938299c17360f7b068383d1c13f60f29050a812ac704204811d0882c4c085a0e4304d1835b27423042904c18ab8459c20fdd19f082e0c14e6120304d1834cc1a0a0ad105b4835b409720a2d05e68ca8267c309830721835cc13ea0bb506928382419da0b5505688988408720b59076283a141f852ae184c1811cc1c860bb519104b38608023d6107c0839041e820aad051e8260c1b1a0cf507368390c1ae60ee907a28ac827ac3040104c18be8416aa386105c1829cc240609a306998341415a20d6d051e812e4179a0d8d1c6082e04148a0d649c30c260c1c860bb5051e8ac841ae52fa184c183e545b420e4305da83f0c1e66092506b94b6860802098305c1829cc13460d330682812941ada0a3d072282f3417020d8c9950c100461420f8106a083d241f2a0b2505dc83d62614338c11b9083524169204c09b90c2d541aca097105224ac8608520b55131082d641f860d8507428f88415a20b69021c83b127c430ced0ab481234098126218799835941ab20fc29910c3fcc1be60b5507e182d641ab20d649c10c10041ea21823067648086150609fd09fe4bf061f160f4b056984a4411cd2bc18200810a41f1609fd06fe8240c1e960f290232829c416aa1971053482c44090204d9077a82f64170a04c505d14b30611c6187914c0493061c120dc49c60c3c441b7128c186c1834dc1e6e04b7078b8265c08ae092f0767836bc38f52341820083894154a043f06f2838241b8a0ee90710810e27c83098307218378c084e046b07934a906081a0cf304a68f10615ba0b9d02454d10614520d8302258354c13f20ef9059c82ae412860b6304ec8122c1d660b930565829e413560f91020182aa25303098317808461c08d60f2704d38134c15260b4307898416c23d60e430551871cc1dfa09fd06fe8240c3bee16a29780c280408520a2904c18360c08960d530b5b8120c1d060efd04fe837f413ba1a77082d877dc27ee0e43079183a8c261e0ebf07b78247c1a7e0dbf072f8377c167e0abf071f838143a3e0f29075486efc34da0ce105b0810d409aa0aa50740810fc162e0497074b83e5c361e0f17054b8265c08ae0bdf0497811dc16ee0e2f079b8273c16720aa906a183f4439d91bbf8500828a4283e153f06e8827441d420aa105ef82aa41ef21b0f059b83b94087e0a97055283bcc17ee0a248a9fc28a41b06139f06a1860fc1e2e0d3707db837dc253d183f87018375c1cee0e0f05c782d3c125e115f021a82754134a0ea506ba836cc169a04cd024583cc41aba15f7072e82bf41fe20993056c829e222bf0a010bb683a041eea125f85a68380c1b660b8b04c582eac1aba0afd0afb44e7e14520acf076782a5c132e047705fb83cdc253f0aa907e882fa413d20bdf069c86c3c087e0aa50fd84747e14b60e5b05ad811ac1cd608eb04d382e1c13ce1ed88a0fc28041b0618bb0f6786cbc1faa0435026a82694154a0ea50bb78350c099e09cf078b8115c09ae0f970d3982ac22edf0a0102258354c1aea0db30cd783c5c162e0fb706bb828bc1d020b3906c8827e415620a53076b82aac132e0b2f0245466be09ae0dd7070782e3c125e0ab105a68122c1f220d9106ae83fc41cb91b2f85008360c30f6176d069b83cdc096e0e81078b8265c08ae0d91026b839dc125e0ecf06d782ac41a8611e106ea82b6426791ecf86c182834329e187b069b83cdc096e0f1704cb8115c1c1e092f0767836bc28a1194f85148360c1faa04d50ac78350c1aea0b4d07078343c1e2e0997069b826dc1dae108e8ac7c28a4099e0acf076783c5c152e0997026b836dc1e6e108f8e3382aa41d120a188d87c27941ef1130f855d83aec13760dbb05dd811ac1cd60d6b05b5823ac134e0e5b06738381c17b60447094d44fde33ee09828efbc2544330d15f786d98297233ef0b4307a18134c252218f68d7bc3acc125e0b8a8e7bc3acc171514f787b982b2a31ef042907c58296c13b6040706c38239c25b20f2907a58506c175214d28d3bc10a4152604d304d3811ac14b608e7079487c14092212d88edbc133c22260f1705d5824bc1b1516b784c183e2c1cfa1ea7082d84c843fae1bfd07a58240c11ce0ce704f38769c08d60e6b04758269c170e0b5b026982d0c255216788febc1004085209830695827f4150613c504ee835a4142a1da704a882b4416d20f510c33811ac1f560a5b04ed838ec12f6040706c38399c11ce041702408506c09560981026983ecc09460ba707d3810e41ad60b6b05cd827ec1bbe0ebf07b78247c1a7e0dbf072f82cfc157e0e3f07028639c242e043508f087d1c2c2f0daf022b812da242f0a2902258679c15521c67026b83b5c1e2e0997055782cbc29cd19e78225834dc096e0f17022b824bc1b5e14e78e718122a31cf0a0106d083b8416c20b9f0740874441ae60e25075283b1416aa0f49054283f7a38cf177107c882ac230cf098307938269c09a60b430216879123b4f1d6309d48269c08d612d88f53c3e2c152604d304d38748c08d60903047384f141e960a1502008260c152604d304d38369c174e046b0735835ac1f560a5b04ed834ec080e0d87020b812ec094e1a99025582b441ea204a3025c81204308a0f110561836e23e8f09830f59861ec1e7e1607082d8461c08d60f2704d3847ac09a60b4307898390c15461c73077e827f41bfa09030b518661e12da1a2c88c3c10a41f160a5b04ed8101c1b0e08e70c8383d2c1cfa04830f82837f425b20d1107944641e13fa1a9905a884f122c0f040102148260c1d8e09c705e38749408d60e6b05b5827f41f560a5b06c38109c11ce0417026d82c6c1f4e04d305a1878641c86))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2907e88125415520ce5049a4ee161cd60ea707494ce163e820ecf1efc8265c1e6e2f2892c2c239c08520f8b074182a0c450a0f4b0b1482ba41b9635050f988382a450b0f8b059582b4c35620a0a9242c7d041e993885823b82ddc167209f89042c260c2f620f8a9782c3b2463320a829382cea24146d3b0584d883d342a6217709182c2edc1cee09d9053c4d4161f160efb05d382d541f960ed29082c11ac11cd3e05871a82b545e520d37059b83cdc1e2e0a9704cb824bc17ee0cf71c02c3bcc084a0e8b05d982c127ff30a01051483f2417920af1047883c24091214809efcc2804145204cf07678273c1e2e0997022b83f5c1e6e0f9707e482f241e120489153c82aa279f30b0905188286269f30a0105148360c7a522b3907e482f2415e208f1074082c2445712b7986c183f5c126e0f17022b8133c155e04af08f08362c2c620af306a14b9e61f920bc90244889e454f30f7107404c9e615ca0aca913cc280414520f09024482aa46f720e80943cc100416620d3106a886bc25f730b0502124dee61a6e04b7146083c5c08ae0f7518c44f6e611c60ad296dcc2b94599135b985148354c1c060fd7051b83c5c132e0d37076b8363c1552091d07e8826c245730aa9069b83cdc096e0f1704cb8115c125e0ecf06d78bce623c20b8b06d983acc62712b3986c183f5c126e2389078b8115c1b660eb302678c4e656520d42909cc299416a93e39820083e0409b13639877882ecc74730a8907798cb22647336e90554488e613420e809e1cc67f414f12c3984fb878241b91243986c78247270733599048c834641e320a55051f88f6412de041f066f8faa42b6123d982008c76411de0d1f068083c0438a21a0098eccfb6413de3ad89f6cceb64093e3ea90be049b6608d60a5a9d6cc28fc59b12ad98500823841ac21f6c9e6cc36d409012cd9821483e2c40b20b0306818c1641b7a0eef078f8134c130609a706d3811ac1cd60d3b06c38109c1fd604bb07438cc241d5a0f2d0d0082a4458b204b904dc82f0c1c860ef510544b16609a208ec9a2cc3f2417920cf1024483a0260b33cc919cc481665732042907c583af4137a308907814ae6616de3399870f8c6a247331a9304c14f66611c20d6107404d666137e0e1f10cc4e66615920e8318ccc74c41735219982148e86412520d290594825f459312a99873082722653304c904e4834941a112c9994c489e2269330a2902258135c125e0ab1024583f441ee60aa90b0b82b2a7633044b058b83a5c1e2e09970497826bc29ee048a9c8cc34dc51820f1706ba8383c171e0b4f04978497a7433040104c189064166a0f350521823bc77d12419940c8c22428412819851f8c06616de2788900cc3e2c1b0e08e707a5827f411d93be984bf83dfc1a020f0118448808473d2090310544e7a65e1204830543837f408d61a009774c2c44090136e987798345413120a249574c133c22260f1705d586bda59d30b7507404d3a614520d3707db837dc149e0aa904c4828941dba040d0506834e256d30a29076a82c541a2a19e705544d5a614020a2906c18112c6d52092f069783c5c152e0d37047b837dc099e0aaf0237827dc155211e104d58262415960a25021283acc1c720a3905828350c1d0208e5076c82fc4168935a9869b82aa24b530a01067082d841d0131a9821483ca47d531c51052d4baa61f7a14f09b54c360c13160d8b0759836cc23c2111307578350c152e040d071c8373c1ec520a9826987aa41ad92f298e84828a26e5315f107cb864c47a512b298225812bc1b5e13929e94c360c162e0f971504874441e2e045706d582dcc125e09cf0c71498a61b0627c9024c83c244e920bc906d983acc1fae0937088983c5c08ae0d430557812bc28f527c985148360c7d920db307598a30422260aa906a183a6411e20cf3081883f227d930a2913a4838d41d322b889d64c2494174a0b549964cbfc41b9122c98ae1824ba7993208916844b3261b06044b06a9828bc155e046f056583dcc13560fa304a949d26471212a110244ad26085209a707d3811ac16d60a5b05e3872c272930a0102258354c1ac208e1074082c5c1d2e176d078b8265c179e092f04d78104c23c20acb06d983dcc1d152049850085db447121a509bc4c42c47c11278998448f822771309a505cf4ae2617161a03055448e261fae0937078b8115c155e04af09084a62641122f0898c4c383c125e0daf05a68478416ba0d8a9d44c265c1dad2a899f848100265130f8b04d38369c08d60e6b047382f9c14560f4a9844cc024178d2089930483a1a7e130dc10e544bc2608020983069a83cd41e592b09858e828f2661304010796825041d592d098200810a413c20de107564a4261eca310987828351242130d89076e4f82640423ff1052f8b3024c130e6b06d38134a5413044b058b83a5c1e2e09970497826bc159611e10e7b4c02616d60fa702694ffc614be3df097f8c3f5c126e0f17022b82abc095e11e107454f7c639221f211af8c10040852098317c88bf041e260e7d07698120c134e0da705d383e9c1bfa046b0735835ac16d60eeb052d838ec1a760abb07dd833ec1b0e042705938399c11ce04db051d829ec1ff60e87053382f9c1bd60b9b07bd8341c1e8e09fb0794825941456305102408c0c4132a2f3105c183bd477620df305d18376417b20e149dd8cc2c417b20ba3056281314716236b106ee83c7431460f2d0688825b412c20f209b58c12cc147a2cb104d683ab41d1a096d07904b2c60852049104d486b8271631bc915e0812ca61630973070a8376417452f318200810a413060e430719810cc14660dc30482839cc135a0f2d0248826a414da096d079c8b0c41b1a0a3d07a4824241a420d79070a4b0c608020bc107e0835e4138a0e149818c100413060b5502058d3441c860e730719828cc1b86090504d683cb409220a6d04b683ce416f232d10252828f41b1a0bc107e082f1265a30b490692839241fb20f209a68c260c17060ef51d28826b41e5a0d1104b689544174609730692824941e8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b5d9ace83b1c178e046b05b58361c084e08e707d382cfc733a0dcd075f8f1b47d3a0e5f069f8247c1ede391902368d66415a61e190549825441bbe0e050c3d4be7608020bdd053e839c46d8a3999074e8110417820e609acece67412fa13689ccec2cfc78da0ebf1d4e8fa761cbe0d3f048f83dbc44e93a9d879f8397c1a7e2e75168e4f27608520f8b1b8e82a0c1d0620250795811a4264212b105aa4dc761d8e0bc7023582dac084e0fa71a8e4f476143a2b64968ec38743f91351d899082b4a4a3b0e1d053a82944099a15c10cc48383a5c3b0f8b021e83c941d06217506be86ec2443b0a2904c18112c78da2fad06f782a7c1dbe08ff07ff83e0c1dfe0a7f0bb6896a41de61db7173a8953456d2092f059783c5c132e0d37047b837dc155e0a0f055485dc423c236e904c48a9b4084a0efd020182c14159608e5049a83814177e3d6d0241825f41bfe0e1d0be94f5b61d8e0bc7023582dac080e0f0706c383e9c5eea04d3054982b324cdb0d3706fb8c8e254db398d1a74823e478193c6d85148360c089609d306e982f4c17de0e9f1046839fa5f5b2dcd12168cc34123e33ac95d6c38744ec933ad851483e2c1fbe043f059f83afc1ede227505d983bcc56d22e7504c58440c125e0b2f078b8265c1a6e0df70557811bc141e0aa908f08dba4545a0ecb047283d2c126a08e7067383b9c140a046b073582dac69d20ec705c38121c1dfa048304be82b3422a60f3e9516c360c08960acb0201826ac1ac6380c9216c28041b060a5904ac835bc143e0adf04af8357c1de62b6905d983f144592098a96e6c28041b06048519668296412b20d6f050f82b7c1abe0ef315b48fed41f8932cd859f828a4087e0ebf048f83dbc1a7e0ef312268aba45cea25a915b489534125e0f17069b823dc1bee0aa9058285ff24a9b0a2906c18262c1b160db308f08350c51820eaf020682aa4152e0b4d04c48393c173a0adc9226c28a4162e0497074b8365c1e2e0a9704cb82e5c125e0bf7079b82bdc1b160aa9058283b542ff9398d85148360c1de635691a7483c5c125e098b06c5836cc23c228c106a183abc1552040d054b826241c9e0edc9046c262c125e0f17069b837dc15520d150bfe4cc3614020a2906c182ad41d6a0cef058f83efc08fe0bb307798262c125e0f17069b8293c15520989056e4f03614520d3704db828641551380d85148360c167e0ebf048f82afc1ede0d3f07ef810fc7a521113077982ecc1a862b6904c5824bc1a5e0f17054b834dc136e0df71a74827dc1552356904c48dba4292608f905f883b6414320dd505a24fdd613fa0a8297bac664c0801377587c5829c41f4a0b551aba8272c092604d904a24d5d61f160f4b069982f941a0a044490bac10f426422024973ac383c161e0f1705cb82abc1e5e35c4913ac5db44b513c759b72881d258eb0faf0565891d61326092a9c3ac262c1dba16d30497481d65d2a20149fdac37dc17ee0f17054b824bc1d5e1a1099daca5546baa2d3507638271c1b8e0bc70235839ac1ad60b6b07d58109c09360b9b058d834c416623b35125a82d7c473124b58200810a41e52241505b48bc1409920b25052082dc2766b04010214834a46daa0b011d524b4d608020429054183a0c5c6a0d291b6a82c047bc92e3587c5880d416be0e4b11cc8109c08d60e1b026382cc416fa31c506e6811b470712035821483ca419d20d31070d8246c1a36046b0735835ac153629949aeac296c08d60e1b026383b1c134e0b311f4a83a0a6dab042907148bd5415060e8307d482cc41c36091b068d811ac1cd60d6b054d8296c53292f55821483b1c1b8e0bc70235835ac16d60a9b05cd82c6c166209a9194c4a5560802042913ca82d7c16021bc907638371c178e046b06b582dac15360a5b05cd82c6c1a622f950714839c465312f95821482d441e51279591cc8109c124e046b04758386c1d8e0f6b17548a1e42065299587fd82e6c1a0e31149f4acc71409a52e9584df82dbc14be0b3f05f68278c1fba3be5070f89252692b309511cc49256147e093f1c728c256084e0a2707138e19408d60e6b06b58266c17f60907076383a6c12b60ae707418e054622b04010214890541c52097d06d4864a409920d250684838041642047504c649056296204289c0ac10a41f161ef10984480561c7e0ebf05cf8397c134a2ad89df2c3dfc19fe14210c5888e627bcb239902138389c124e046b06b5823ac1c36095b07b585a4a6dcb0919068c8297c137e0429051f812fc16de0e1f08248e396167e093f11cc4c3961fda37649072c3b2432520f6907944dd961bea2765853a8253276cb3d9905004ad961bea0f4c99b2c478408960d8b05c583dcc13660aca9cb2cf7e42eda346507eb824dc47120f17022b82abc095e11e106c583dcc19e61e2c9a32cb9e4140124659a2c8280270cb04270713811ac1ad60ec704ad8630a6f4b16d904c149e96167e0abf075f836fc1a7e31a51ba24b6960802098305cc83e641202116098d2c2af4173d21a584d383e9c08d60b6b05e387722754b040102148384413520481051081322694b0401021483e2c624a0a4b05e5835f41da60da705d386f0c1cd60d6b07b48126c17360d07026483e3416820b709892c100408520ad304d382e9c08d60d6b054d85e2417360d070714836a4171a04c9059083422604b18e104d7480962e4225849fe2c3e2c11ce1efd020a83d2a778b0b8f07c783c5c152e0aaf06978d71623c20d8b05c5836cc598931c5821483e2c1f520b2d12624db16085216090c844eb161d060a83023e829f42e4217889662c360c55d219529262c2f2c16f938c587fa82f44398130c582368de22418b0cfd04b44fd16086209b097a2ccd145689374596a28ad124e8b0d8304d28bce2568b09a51a7c4cd16140209a51e948f6625a8b09a51b944d5161f460e6304fc4e51619ca08f113224c5161f160f4b07498239c08d60aa69322c23f412d13a4585b68120c26220d869122c7d0409993c45908283d2a588b0d8306a18e5241b260a2305728528a408b) (ReplayFast.packedGroup 6 0x40507684af2e0802098307c58296c1cb60b5b0235839ac11d6099b07638281c13ce0ec9074182c8413ea0aa31165c27f437b20f529665c10047f160a5b04ad82d6c08d60d6b047583c6c1336047b048383b1c12d609e704e483b2463160e830541864a474963e0b07c682e3416820b2102404e92e0802098305cc8116412020f8b04fe86f241e960b7102158372c1f093f8b97058c62c14be338a93c5c101467693b8b821482da41da1338b84c18da2c7c160a8307c682e341ea609c317854c62e08020983069a82cd41319368b84c183e2c7c160f8d05c682b4c1ea60ff904e18bc2c1d0625f3049682f2c770a0d9a9785c10041d8e09c706e388b8c08d60e6b06b583eac1ff60b9b04e48838c168204749085c3f4421c13e0b84f18d2525c170d070583835ac16d60dc707cd88fca44170b6707b3835ac11d60dc7022d88fca501704bd1e944c02e134e0ba707d3811ac1ad60b6b052d82e6c178e23f392f982a0a7be73e3904a24b7ce097a34d29af9cc38c325125f39072810a273e70dcd18624a7ce55e60fd7021b83c5c152e08f71f49827dc52112af386e483f241e1204891db28238470660b1706cb83d941e2e0b97077b82bdc6211277382258e8e41b920eb307eb824dc56f20f17022b82c2c11ee0df70557812bc65c638049b39ca77416992673850e837d45c652a73856c83b0264e70a0106c182c5c099e0aaf07408350c23c209f1056c836cc1d820e5704ab82a5c172e0d2f02278fc0a7b670a291c1982aa416ea0d37078b880ca63670d83077082d8419c225a91c1982c5c092e0e9707cb83e4419ca0f17054b8265c08ae0e0f0217824bc175e0bd70727826bc139e11e10fa0889d41d4a0aa505c48dd4c54820eb3067e891d41a852e339a1983e441b6204d7076b83c5c132e04cf0687892126867264316a183d3270670a010a40828a260670bd10740480ce14020a29026b8383c1b620d4d07c883644141a14809ee9cdb4c21221771069b83cdc1e2e0997070783a5c1d9e2cd29b69c135c1dae0f1704cb82c5c099e0d0f1669c7d042fa534d38528894741c3a39530fa085dc4099e1ce106d84dd4e1b060d531d8c836cc1a86230515208387417253553996187d045c793953869b83cdc1e2e0997070783b3c57c5365387ea828d42ee20999079b8265c1d2e0ecf12d487d045c7a39189429c34dc1e6e04b7078b8265c08ae092f0767836bc3e82336491c9c2b545e520b37079b82a5c132e0bf7067b8bee24327171107a34fa4e08960b1705578f24c76ca24650472853dc5fe13c938514834dc11ee0aa9179483c141e122c3906a24fc4e089611e10a5182b2a4e270e8b04c584784604a1f409189c273c34c2045707cb8ed924a270e511ca24e44e7426095d06f882fc415523d4307408128450053a1385008360c1aea0b7506a183a041a1a21089209c3bcc151204249409cf1141d8d301385448f8146c713fe385698bf8e1f4e0b6b05e38748a77c70ef31e314af8e1c3a0a75112248f8e1c622ee29ef1c28a41d52097d05548120c1e120f1507e883bf414312ee387548e90a6dc70b8b06c583dcc2c5a28c09971c2c54159522e387638371c08d60d6b07d58296c173636c49871c5f84080120e3820083b241f1a0b211e6c49d8e4d460b3e9db1c3c54152a0e53077648d8e1b06044b06a98288c1d66041307318298c6dd20bf707fb82a5c08ae0eaf06a782b2c08060edc9e31c360c08960d53069b82cdc1e6e04b7078b82a5c132e045705e7824bc17ee0cf706d7847841d160bb3051183acc160a041305658398c162a0fc49b51c2a94668526a3852f824f465452aa39bc483cfa65470a0105148360c08960d5305f183f8c1c7e0dbf075f8397c1a7e091f07b782afc1a8604cf07678273c1e2e0997022b8135c1c1e0a8f021783cdc091e0f97055485dc44b5227c3070e829d47d860d4d06fa82834139a0e8105c8875c4175a0e2b07c949f0e1e7e097d085883a0c4b860ddf1f6182874657925c38bc08269c08d60fab04bd8d7c27d870a010702836c413620d9104e883a0265870a01026783b3c139e0f1704cb8115c09ae0e0f079b83e5c1a9a17710506836c417220e8099a1c3454131238049ea1c99b414512d43851487d04099e0ecf078b8265c09ae0f371d82810c415512643969e828a274873403071282f541faa04351d81827cc1d4a0aa5049e8297c087e0abf059f838fc137e0dbf075f8397c1a7e091f07b7896a419c222bd058b83e5c1e2e045717818375c1c1e0b8f04978273c1fe22b7d12418aeb46579248386c181034089a0d4306d98fc0e2e62048a9781c96a41bea0a1d1c1e4ec0e167e0e3d04f9826fc157e0e3f023682a9414be043f115e8adf41cbe0d3f048f83dbc657a2d1d053a8387435920b910ae04d00e71ba0d2504df8dff250070e8905068e1d4169a0d7516624dff6127a0a5f199e88af41d7e0d3f18fe8e7f415fe0d7f159e4e7f6157e0e3f13ae4c7f61c7e0abf167e8277c1ebe29dd1e8e8b47411be378915be8b30259fb046d13be827fc63ba2b7d079782e5c161e2d1d1f0482ffa4efb2b7d1d5e82cfa56fb040104c183e2c1d8e09c705e383f1c08d60e6b05b5823ac08360fbb04bd8109c11ce0417051d829ec14ce0be707d3837ec15a631bd0b1483d2c12ca12c305aa8390c611209e5025183a8c1e2613d9076883804121237750be44c6f613060be504fe8c2246f4a0b431f204eaf65cea2d1d195ecf8241e7d22bd8f7885b241d8e09c706e3811ac1cd60d6b052d8291c1a8e0deb05cd834745f392b3d93ae82cfa667b371d021e8f2745c392d3d87078343c1e2e0997069b83b5c155217711fa24b8f65a3a0e1d07078343c1e2e0997069b83b5c2ee20db105c886b22707b0a29058b8125c1d2e0f17054b8265c1c1e098f079b8123c129a0aa9053a83ff408620ecd05764a7766dba044a98eec360c089609d306e98262a6dbb0e0f058783c5c172e0aaf0797847841b160b8b07b98738a71bb093d055f838fc1f16221d04a58297c56b9275d86df83afc7d39)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29f29b9bc3fe41bbd2737913d8136a766f0de51d644acde1bca0e09077448cde1b322f449e9bc135c3ac20d83026b83b5c13ae0f1704cb8115c155e0b2f179c498de7b4e0e0f058783c5c172e0d37055783cbc2ee211e119d382f54406f39d705c54ff5e1de6098911b183a2a4faf168506b64ef5e72320aa895ebc112c099e0ecf078b8265c125e09af0a734e75e1d6635fa94ebccb5c1c6a2f29069b812dc1e2e04570497836bc4ccd32d786c18e59408953cd785148107421422b6702548114475cd30d7870f8dd9c1c7e0a0105148112c7ff20fd7021b828dc126e0f17054b8265c08ae0ad3058b834dc136e08f706fb82abc1f5e0ed70507812bc134e11e1023583c1c1b0e0acd124b8114417220aa91dd383a041ad236a304e884704087e0dad10cb828641eaa0a950e718fc4a432f0a29022583bf408060419024182b2c126a1629047282f9475920fde924bc280414520f8b0558825444032251705258124c1d0209d106e882aa417be0ea9147d8ad224a2f040104c08120415ea0f6c908bc3cfc542e041d071f856044e0a3ff8950bc28a41c7e0ddf13148ffe414a20fd7021b828dc1e2e0a9704cb834dc155e0eb7076b8283c23c22513055882aa417d20fd107f48b6e4126931e78241839f41e953ee782148939c1e5136e7870283e4475cf0db1076b8265c146e0fc905e4812244e8d24e7856983f94134e0b550235839942f1211229bb3c864c7fc609f315844ad9e145204d7076b83c5c132e0d37051b840a272cf0e0f068783c5c132e0b17069b83b5c534d26679b718112a74cf0a0105148354c162e0d3704db83c3c1d1e0a2f074082aa41d9a090d05e883ff476c63cf89dd3c12246ff52ba786c88a9ca674f0a01050e89fea7b4f0a1d137d4b69e1f123fe304ee83f747d4d29a78514836c47d8619fc9f53c3afc518e0429071f836fc157e0f6f069f8247c1cbe0b3f1b298871c216216b10f9083ca41ad22e271293838941d4a0aa507ef810fc174a0de509f04949e7d3a29dd1d4e8b47449360a93180c4b89e14521f41026783b3c139e0f1704cb8115c09ae0f3707cb82aa44b523dc7050282f7c15a609a70235825ec698e35f105688408a7b8f0a011a8d8aa8c143a0db104d882644606521c786ef8381446f604290236842c4657a0e1d128e8c6cc1ad21eb09a63c10a41bfa0f291463c3aa44ec635da9063c2cfc1b7e2df3079f4dd1e1c3a294693a3c280414520db109a08135c1d020f1707b88d6a24a8f0a0118a38360a528f0e051ee94c51e1c460ac104ec4f91e1dc23b65058b8125c1d2e0f97078b82a5c132e045707eb82adc125e0baf072783cdc135e09cf0514836fc1d7e0ddf128982aa41e122d8786c18269423c2274506e48b11414c60463056e811741d1526878712837241de20fdf0492810fc23c20d151c024921e11c63c749c43c38642b620a5b04ad811ac1ad609a707138f6e415a6239913d282e7a7a0f0a0105148360c4bf6091f1ffd812d4156a0eb505bf82d341c3a0e0f068783c5c132e0d37052783b5c2ee20db104d88114449f60aa89ffdcb8f41e7d2ffb85e58134a6ff70f091c1949fee4df638c507078343c4c860f1704cb8e8aa6bf70db30b29497ee14020a2905f083f8415de0e1d168e863041d6126fb85008360c099a0f4d05ba835d417ea0ff50fb0493ee1fd209e9026e4a3ee09a609a7023583c1c1b0e16290566837f415a208ec99bdc3f7440f5237b8fa08273c08ae0f9712d48247c1ede0e3f06df8377c1cbe0d3f07028d34c6ca626731551489ee1cd609c69e3dc2a94087d2c7b86fe83ba268f70a01058b8355c4471287b87d7824ac1595207b9f0588e642ba230e29bddc3734433127bb87c583eac12d6046b06b583b1c134e0ae7074188b2c150529bb823583b1c404121bb972d838941caa099507ca83c94164a0d2510ed83a0c15060bbd077e882ec11c61d230569482ee1d7e0e3f072f8297c1b7e0d3f048f83dbc127e0abf07ef810fc14020a29121d82cfc1de60d3d0edb8744450a60bb314ee8ef141316092f078b8293c7225243b9ced8c0ec7c1634a4981dc86943b922ea90f7882b4c08d60beb079d8241c2066318b16d28f82a6bb7042912edc38a447c539db98ed8eb14694931db84f189e2a43b7098307638371c178e046b06b582dac14b60f0706c38109c082e0d07025383e9c15a604d3047182d0c56b6044318c58378a56b70a5f04c18f82c1c860aa302148c56c1bfa23e307944c56e1ada37a50dfe82b325cb7300b16658ccac167e0e5f1e4d8238c15a60f5305fc810141b2a0a5f1fcd824fc78353f9b82008260c1d8e0dc70235835ac08360f0706c38109c082e0b9b07648deac5d360b35079a83db25d370401183582b341eda08ed0590837f471553c9b87188b46c127e389a924dc38f47a39389b9e0d83b1c08d60427052f8260c26423c2b07a98382c7a560ec302398390a5a370e3f188d4d46e1c3a0a751aa94e46e1c1209091c554c46e14be0dbf075f834fc123e0f6f049f82afc097a39eb1e0dc3a0c15060dfd04fe858a408d6099b0764897cc1cb60d5b05ad8af2c1cd60b6b04758286c170e048704f38b0aa73d7042907638371c08d60d6b020d8296c080e0d8702138239c082e0b9b04e483b244ed6275d055283a94087e0fdf0704829c41e51276b8200810a475562e3d079f8eeac17f20d951bd58c1ac1ea62c6b050482c8412120f290676810fc1d520a7104fe82a9467592c6b82148260c71560f690b94833b260d7098305898b8ac24060e429bd5c100414423b8a9dd5c100413060ad3026982d0c7c820a930789878641d460a211fe28ee2a7d570a0107a681334141a2ce89d55c37e417aa0e0502698b9d41bbe2d1d054983cfa71570401021483b1c1b8e046b06b583eac14b60b9b0c788120266570d67136c8882a7a570f8b07638371c08d60d6b047382d9c1e9609cb0f614b8ae1f16202107898a04a74570b17076b83a0413220db09e15c4c8414152c2b820083e2c13fa202107a582b3417960f6d02698288417f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9af08f09c50419e60e8b075982b2c092a2045122f5c50614520d83075f8350c72920db3021182b9412560935067e855828c830d8302258354c1d7e0fa305298132c72916241875f8c73a848309bf069f824fc14be0e5f06df838fc1c3e0b6f025f82cfc17be0ddf07b78247c157e0a3f077082d8419c225a9058b8125c1d2e0f97078b82a5c132e045706eb82edc1cee0e0f054782e3c085e092f023b82ddc1c5e0a6f079b829dc091e09af04e79060413da5e00a0c0c112c1d7e09dd0fa085db423c204d504ea83a94154a730102369e20468827c8106798114c29cd7c8186c18112c1aa60ebf06a18294c1b6604cb1d8c5e2061d7e0fd102588c6ca91030fdd30805c20614520fdf0492810fc1de60a891df188e4cee030aa9047889dcace030b0d16bf8b514173e2da70471889d2e6030a75070e91804129a08fd07f88920ada030d43022982b2aea030b19049f8387c1c7e091f07b78e21ad2030ac304a25240608da28deb880c397c8201510199bd98406161a36aea080c3dbc1a7e6e00af00c36fcec016e0186df838fcec030ebf048f82afcf801460185148387414ea30e504a68273449060bad073483fc2f803440105868dabc11c6337b05cf83cf4466d440184f98fffc167e2d7f071282f541d4a09a5055288ffa7fff0da1059f8effc1f1221ba9dffc2e7c634a2d4499ffc2c344edd23ff85cf828fc097e09bf137f497fe1b06396702668faac1e9a0d7507cb8103429a126ff85b78bdfc080a0d95022a8dcdc127e0e1f07ef810fc1a7a09ed1ba38fc7c1e7d2f7f870f824fc097a09ed1ff18238c7a0e2e3d156f4b5fe097e093f052f82dbc1c3e0a3f04df834f45cff267f058c8bb7a4cff09ed12ef837e417f2373705ef8dd1c14020a2902258d94c4e7e1f41026782b3c1d9e09cf078b82a5c132e0457026b82adc081e0db7079b826bc1f2e11e1165f83a041ba21c67055483c541d12093510858c9e2597f0a2902258364415620fd1102282aa415960ce504f8883124e7f0a0106c18aba47a6e246f14058e0fc15020a0d06e88d9cc15620d7507c88350c598a3cdf049c83c541d12385f1a3d82e741e2e092f13894e0fe14020d83074082dd41b220b4d0558810341fa20d431e6f8c9cc13e20f17052b8ae9a4bbf21df176f8b69c11c634de90efc3cfc6dbe2edf966f82e7a6dbf0f8916d38238c55bf2637146f4cb7e0906042d17ba4f37e77ae0a28966fcce1453ad34df870e812f448de17f0946fcdeec7c120f13058983b1c7c82046b1cf74ed7e3e86040095afc10a414b609db165b4f57e1f16044b077e827f4135624b707a54c57e080204810b80829ac1bfa3cb707744e97e1f16097b06bd811ac1cd60ec706738c79a48bf354506c14e17e1b06093904d082d5c1eae099705cb83ddc129e09f904b182b72473f0db104d883e441fa20dd11ed94e67e14023833074083e44162e0497078b82a5c156e0e0f05eb8393c1e9e0b4d05c48c27c1f3a0d9d04b44c27e08960e031c5b4fc7e763e202106e38e46c20113b1f8200810a440420ec704e38371c08d60e6b06b583eac14b609db026d82e6c583e0e09022482f041e52216f05888d2da583f0401021482b2417020a71024083ca41b822c7a97f7c100413060f8b07e08370408420bc11e37833b409460b2b155b4e7be085225db18f7c10a41f160a5b04738105c2f120f29113783d2a65df0d8307318d3ba79df09e5109c8fb9a69df0a6304d0493be162e0e97078b8265c1fae0f3717948ffe26edf0fdd13b7cdabc15c609e311cc8109c1c4e046b06b58131c1d8e09a704ad8deba42df0401024083eac08d609eb04cd8aa6254df08e7023583d6a44df0a151bd24f1be124a0dc49637c10a42c920f8a9237c383c161e0f1705cb82abc1e5e11e1101b4debe575e0919068c8b6ba575f0e8305418e6bc08fa21ae96d7c10a416de0e1f07944e6be30f23eaf06be886be13fa20849f57c3e2c5ff60b7c9b57ca2bc1caa095505b78387c15a60fa705b582f1c28420a3f1ff14a2be097e0a3f04c18bedc1bf20bf907fc835541b2a354f05c1838fc16de0e1f069f83afc1b7e0f6f055f8247c1cbe373715178f33c173d2a2f84d2836641e7a2acf06d08ed941ac208e1058b8125c1d2e0f97118983c5c152e0997022b83f5c156e092f05d78393c135e3ecf079f8c73e5b0e25131dd34fb3e136a0f8d0683835ac1b8e20209567c790c1e7e2bb7150b4f33e699e29bb1b074d33e5fc628cf068983d4a519f0f8b1b07811ac133604c7076383a0c15061bc904fe82df41e9613c91af94d53e741e0ecb098182dbc08da378f1c27826941a7e0ebf06df83dbc157e091f072f83cfc1b320f3d150b4e13e173e0401021483e2c7a1e390f147b4de3e1b420e3f06c18112c1a7e0ebf06df83dbc157e091f072f8dcdc17be230f04d283cf476ca0d990bb682c5c092e0e97078b82a5c132e040f05e7824bc16ee0f3704d78478415960f73102283a2c14461be29187c2e7c7a1f0401021483e2c4376390f85d883ec46b6e399905cd82f2c5d6d360f87d58c38c43753a0f987b83734123e240f05b78387c71ee0b9e9207c26941cbe0e3f04c1836641a7e29f706d082dbc1c3e202107638371c08d60d6b02138341c676e0e4294fbc3dbc14520d53070182afc6e6e0bdf079e811b47ff20a371adc8265c095224391b734e3de437628f793dd8c38a61ef0f8b10bb8f5dc134e0fa7023582dac11ce0bc71fba83d2a7aef357718a283d4a6aef2977023582a9c7b6d2977820b827f40955217787c58f1dc1ea60e9318a283a9c16560e6b04e382a0a78ef0f8b04d383e9c08d60b6b047382f1c1e960b2b05414bede16de0e1f08018ff8a776f0a0505ef4aede1e7a3cd699dbc33d4171923b784b8812027b6f0f8b0525862826b6f0401021482ec41f620ac907f7486de08960eaf143d4bade1ad60ba707a949ade08d609a707a94aade16f60967073983712796f0e6b06ed4b2de58f60f289a5bc25f414d124b7876582b2a716f04dd056e83aac140520b7877882ecc6026) (ReplayFast.packedGroup 6 0xd8307c58112c1d7e0f4b07659d02415520d37059b83cdc096e0f17054b8265c08ae3499053783b3c1b5e090b06d99b4047abd7409850083afc1fa20ab1097e8135c15020f170a495c02608020a2906c183e2c1d7e0e2d07a98269c174e32890235835ac1fa60fab0473812041e9609c107e083b2c556e34990791937c61e2e0d37026782aa41a860fd10bb7567c6852251f131d09c584090551f1820083b1c138e0dc70235839ac1ad60fab026d82e6c696e1415058896982d5e30a29075f8238c3e8204cf076783c5c132e04d7079b82aa41fa20ab105089c5444e6e0a68b478d6ac45b4e08e33cd8924041e7d40f1875f8b9fcb5626700b7b8c397c87814f718200810a41d7e0e3f072f836fc1ede091f055f834fc127e75c12ee082cfc13ba0bdd3ed8899fcc5620e2505ea83f54086a04d504ea83a94154a3c7b0718828446a360fdf079f910c417f20ff906ca811546e6e0bdf32388292476be0d8105f5811ac1f560a5b15af812041ea20f28b238c3afcbd224bb10fa08342c099e0acf078b82a5c09ae0bd7072788e7c15620a4d07e88374417120edd077e950c409054bb1875f897fcce224291163798e42fb630ebf2d588b69cce0208e3021a83a94f56279b1875f833844b520b17074b83e5c1e2e0997022b8375c1c1e0a8f05c7824bc091e09cf39805eac6d5620f3ead58c37e4e5616ab185ea910c4e5630bf907fc90902c5630429075f899fc1c4a0bd507ea810d409aa09d5075282a9478f60fdf07188d46c1e7e443105fc83fe41b2a04551b9b82f7c8a62090306fe8b1bc56920f2907898296c8122046b0471810ec08f60bfb054383b1c08ce0de730a8514c6080204292a188120c1d8e09c706e3811ac1cd60d6b07d58296c13b60a7b07438299c17360f29159b838241ea2048104b883d2408820f8104d6825141e260b130699550c6177a0e7d2c18510c65b4e08e3146f560c61452044b06a983afc9ea22da705fc83fe41b2a373705ef9134417c60fe30fa083c2c099e0acf076783c5c152e0997026b82edc1cee0b8f021782ebc1e9e0e2f079b826bc473e0e4d04ae8951c9da20d2b02658409417260d691e1c53b460852044b06a98380c1d7e0acb0529824ac12260f5304d3811ac14b609db07948acdc1ad2095105018563c710944d1821483e2c1d7e25ff22a8811ac14b609db04738105c1e524991159b53d4608520f8b075f8238c92020bf907fc836546e6e0b5305ef897fcf6c20a4922a8811ac14b608e7020b9a64456bd4551821d811ec1d8e09a702339a942e2a363a1078990242c2a30401075f897fcd4a263a10789828ac812209ad071999c4408820fb4b528c240c1cfa745107a99ed8412926c51069994e42d8a3098307a19a402e8a309830589810b41a66539125509fe441c860a2707358281c170e32debfc8c10a413060a73025589f5c142e0e1706d1839ac1ad60e5b05bd893041e51539184a48f7cac7235e910241828b4165a26b7021483e2c1d7e0a5b04738105c403269918794926461e96095106b4834ac09560fb3090b57a4608520ec704e38371c08d60e6b06b58296c1fd60b9b079482a441c12097107a450a461d960f13073e9024414225711020083aa416226de1023583eac090209090a0a8badc17354091ab88829c4696e04db07358369c1ea5571195a483d4ace230a0102148260c1f160ebf05a99ed8414960ecb073e993841dfa0dfd2808978441e520a5b023582fec150e0de704d6828ac09860fd31f20920441f695e1182008280413060ebf05388d2dc1eb604db056d83b6c08d60e6b05b5823ac1f560d9b04c383f9c282a09ad05158242409860fd302408f90490233b1904c09b382a023040104c182844ddc20ea905889b78408d60fab04bd812041212141506cd839ac17ce0a2b07a18f9041d4604a306e25b7861452044b075f8266c1bce14150515810241fa63499078b834dc136e0aaf05548842c15956ee18500810a413060ebf07948296c08d60beb06f382a441456098107e983d0c76323e413670c3a041e460a0d06e88653ac9c309831d2f8120c1d8e09c70235839ac08360d8705f3828ac1e863e41055183a8c09460ced1bd583712f6c3040104c194184e2c26a6104be828b4b2c2046b05f5811ec08ce0a9104b883904128a0f43069956586080e0d8718f78bdd2e2c3040107c5827f458de0f4b05888239c15ce046b06b58266c12d614152d30c242409016a6184c183e2c09060ec704e3811ac1cd608e7020b83fac14f60f4b1bd28f90415860f4304a2825c414e20a90a830c260c1f1653a131d083b1c138e046b07358239c082e0e8707a5826b413fa04c31bd28f902a7430bbd2ad058e861f16048304fe8b1bc1e960a711537829a2ab430d83022583afc12fa09032550834ace14204d7056b83b5c1e2e0a9704cb8133c155e0b2f056583acc436e048b04c98654a9543040107c583d2c204a08e7067382b9c1c12046b0735835ac13360ddb05c3825ac1e92382111db5c2860852098306959f4841f6604ab050b8385c1a2e0e6b06b5823ac1cb6093b05bd83f6c1e520e0911a083a8c1b897d2186c18112c1d7e2bd70cf3984841a860db30245824bc1a5e0f17054b82abc58e9612185148260c1e46040d1f208130c15860f433be096f0413824c2107e883cc41552399f05ba827c4169a09690ce18243a98430a01051483afc1562189d090b836441bd20e81058b8125c1e2e0a970707824bc1c9e3c4105a65df0612e204c104a282bac16d60e7aade0c3afc2e020d6907048485c12a2315ea1e0c2dbc127e5dc1869f83dbc9b830e1f2f005d706161a71c0aae0c2c641aaa0e6f04cf83e7c08be0d9f3a805c706ad8276c105cf824fc14be0e1f05b7828fca20176c187ee82e7aad830cdf07bf8ef949102045ead60d0904161a0bed071f8397c08960ebf069f824fc14be0dbf070f82dbc097e0bdf06ef83dbc137e091f055f828fcf80209dd07ee82e7c134a0d99119b8358476ca2313058b8125c1d2e0f17054b8265c081e092f05d782ddc1e6e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9e507948eedc17be3de3186b83cfa805309953de497f261b7e0ebf06ef88cdc1c0a08e31cf98845af7930ebf06df88cdc7ff220b738408238c1fae0e37049b83f7c3bc20f1705cb8115c75920aaf07e7812bc087e11e11feb547261d7e0f6f055f88cdc173d5ec986df8247c1ede0a0106a98380c1d7e373705ef82afc173e0d993da482c347ff224ef07eb810dc146e0f17054b8265c1aae0d37055783adc1dae0a0f06c78a69c23c22cbf0740812241ba232ef0e338538c74ce091cbda4c3afc4cfe0b3eb5a4c3e24969375c1049f810041d7e0e3f37b88277417ba0e5f06df83dbc123e0abf069f82cfc81e20e2505ea83f54086a04d504ea83a94154a3c7b07ef9a3c41c62351b079f811b488624f7105fc83fe41b2a04551b9b83aa412fa0a7105ef9abc44bfe6c8905a999c44149256890241827f48f120a6907ad82b6c08d60b6b38c48261c088209aca3c4c28a41b060ebf050882c44e312046b04f5810ec08f6046707309b14413823e4129c8834cc1e460fd30765937c46931718982008260c1f56097b0733812041f820dc50251839caad13040107638271c1b8e046b0735835ac1f56097b06c38136c5fde2ee91a5b5b226080259f1052494c241d8e09c705e3811ac1cd60b6b07d58239c09b60fa71a5b8284416220481021083704f6120e2d07a95ec261f1620191d228292c1dfa7108a984c120ce2a20efd04fe828441622700938848239c19ce046b0735827ac170e2a8907305c4261452) (ReplayFast.packedGroup 3 0xaf8a9d4ce7cc1e7d63a9851483afc7fae0a893b805b6a617da0b6f025f8297c147e093f075f8387c9b82652904ee8ed94466e0b17024b83a5c1b2e0f17054b8265c172e20b7384083f5c125e0bf704d782bdc1e122686a154c3b84c6517ca986c18398c16716ca986fc82fe41ff20e5f048f828fc14be093f07b782dbcb5820ebf04f996ca4134a0abf1dc48387c1bbe0d3f25a4837b417da20c6ad94c36fc1a7e0abf31948387cfa516329875f82c345afd7d29859f82fb4e2026b4904ee97b24a391652985f68ddbce20276c104ee83dbc157e0429075f8366480525fc906df88cdc7ff220b7047183f5c1fbe1f210b58842c43bc20f1705d2834dc136e08f706fb82d54160a0ee51209810fc766e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd55025f9b2a2bad30a5f075f824fc1c3e0b6f051f812fcea02652919ff9b6a41b4208e106b08ed9413ba0ddd058b8125c1d2e0f97124388cdc1e2e0a9704cb8115c416e0fd7055b82f3c125e0baf023b82ddc1c9e0e2f079b829dc135e09cf07ef84784c7527ca9021f94ea41b9a046d31208f91c8c820ab90b588778479de3ac905ef8eedc1dca) (ReplayFast.packedGroup 1 0x71f8397c1ede0d3f04df95da413da55c1052f812fc16de09f3051f8387cd6920b9eabb4c247c13e609a506df83664157e42a9059f82fb4bad2)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 79, 86, 97, 106, 110, 113, 128, 145, 168, 193, 213, 215, 249] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h79, h86, h97, h106, h110, h113, h128, h145, h168, h193, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b43 b48 b53 b55 b56 b64 b72 b84 b96 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
