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
  (∀ z ∈ ([(52,false,true),(19,false,true),(54,true,false),(31,true,true),(59,false,true),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(52,false,false),(19,false,true),(54,true,false),(31,true,true),(59,false,true),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (52 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030))))) (.fork (.fork (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 14844279480323) (.fork (leaf 41233498071043) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96217938927759)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46731190509573) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 48932092846103) (leaf 48929945329673))) (.fork (leaf 48932092846101) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186381) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 54428308889603))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 99517145063557) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833174537) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997156145060937864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 64325255864341) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 65424767508503) (.fork (leaf 34638307680295) (leaf 65425170161715))) (.fork (leaf 34638307581975) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 42336097181701) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 112713432342661))) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 118210990497927)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 59929625468941)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 1695823) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 62128917192783))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 114912724066449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 64327403610181) (leaf 48933972254741)))) (.fork (.fork (leaf 64327403610133) (.fork (leaf 102762089264516544363790356) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631495) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136903761928345)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 121510330736797)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6778806307) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15772459235) (.fork (leaf 15772475619) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835670185))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 1974385) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 136905641074869) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 69826975162423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 2039929) (leaf 66528440393817))) (.fork (leaf 66528440295513) (.fork (leaf 66528440164409) (leaf 66528305946681)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4309327) (leaf 4211027)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4358521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407695) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4489627) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4424185)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 1335435)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 1335443)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (.fork (leaf 1990803) (leaf 10939990040))) (.fork (leaf 109961363914776) (.fork (leaf 15771828248) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 483363)) (.fork (leaf 1532067) (.fork (leaf 13423108168) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 95669054717996))) (.fork (leaf 15771992108) (.fork (leaf 16308863020) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 15772057652)) (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 1925179))) (.fork (leaf 1925307) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 16309092424) (leaf 15772254284))) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1925235)))))) (.fork (.fork (.fork (.fork (leaf 738238467) (leaf 1275109379)) (.fork (leaf 738254851) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 4496580611) (leaf 9060786307))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 13087334531))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 39033266823171) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541129293829)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605869319544422404) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 42334217707533)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 43433863553039) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 1204243) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108525670533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 1946378259) (leaf 2080595979)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))))) (.fork (.fork (.fork (.fork (leaf 6107389979) (leaf 10671595675)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 121506572230805) (.fork (leaf 34636696870935) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 1318945) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 1335331) (leaf 29140078370853))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88253503491431971867082756))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 30239724216359))) (.fork (leaf 56628540203047) (.fork (leaf 88858040197222780681601030) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 31338833174565) (leaf 22542605918217)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 95119232770189)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943849737030778894) (leaf 96218744414351))) (.fork (leaf 105015105904783) (.fork (leaf 129968307114532419996532878) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 1482805) (leaf 31339638464533)) (.fork (leaf 64325255864357) (.fork (leaf 134702859460787) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680279) (leaf 93696104730989123407855638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 68723839311917) (.fork (leaf 139101174472885) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 140200686117047)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 12953575609)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559201))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 137221566956385805480247430)) (.fork (leaf 48933166964805) (.fork (leaf 99135754527527676485877828) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))) (.fork (leaf 59928551661581) (.fork (leaf 121510062301381) (leaf 130306155323589)))))) (.fork (.fork (.fork (.fork (leaf 130306155323533) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 52232104501263) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639713752531290929283214) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253))) (.fork (leaf 134704738771093) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 135804116164807) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 1794139)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 139103053717709)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 53332690051105))) (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7718363235))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 16309313699) (leaf 15235309731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 66528037642313) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005018599635) (.fork (leaf 68727597867061) (leaf 64328208916533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 66528306077785)))) (.fork (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950812216) (leaf 141303956300021))) (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 141303956283609)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 8389615731) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 16980599027))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 139105067245805))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 140204578889967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4243715) (leaf 4243725)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4260135) (leaf 4309289))) (.fork (leaf 4292911) (.fork (leaf 4276531) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227385) (leaf 4227389)) (.fork (leaf 4260161) (.fork (leaf 4243787) (leaf 4276563)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4260185) (leaf 4243805))) (.fork (leaf 4227429) (.fork (leaf 4260201) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4538755)) (.fork (leaf 4424069) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4456855) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4456871) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4489645))) (.fork (leaf 4555181) (.fork (leaf 4473267) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4456905))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4456913)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 10200834072) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 112160387203096)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 942115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543666732) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 14698332214) (leaf 12214755382))) (.fork (leaf 1597499) (.fork (leaf 13422362683) (leaf 13423304776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 13422362691) (.fork (leaf 13691805772) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 13422714952) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 13691150412) (leaf 16309125196)))))) (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 37716295688) (leaf 38119047188)))) (.fork (.fork (leaf 38253281302) (.fork (leaf 38387613732) (leaf 38656098346))) (.fork (leaf 39461732434) (.fork (leaf 4964915) (leaf 5046879))))) (.fork (.fork (.fork (leaf 5128809) (.fork (leaf 42820592185) (leaf 43625996859))) (.fork (leaf 44431401533) (.fork (leaf 5505687) (leaf 45907976769)))) (.fork (.fork (leaf 5685933) (.fork (leaf 5767863) (leaf 5849793))) (.fork (leaf 5931723) (.fork (leaf 6013653) (leaf 6021709))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 3 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 4 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 7 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 3 1 (by decide)), (sz.scIncC 4 2 (by decide))⟩⟩, ⟨(sz.scIncC 5 3 (by decide)), ⟨(sz.scPropC 6 3 (by decide)), (sz.scIncC 7 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 4 (by decide)), ⟨(sz.scPropC 9 4 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩, ⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xfa207a281d106d160b4403450ea2c1a880a8a094500a20f228391703220d22829140488388a0c45811102114008a1f840f8503c2f0dc205c280e143b081b0a05858261006143d0a0e8406850d42e0a8402850e42832101214110b00420f8283c140e08360a0b05f01820e82834140a08120a01058781038140c0a1a040a050102e1c040c0502028201000143ff307fc03fc86fe417f007f21df9e0df805f90cfc827e007e43df3077c037c86be415f005f21cf9c19f009f208f9007c0fbc83de607781b7905bc80de075e41af3f02bc04bc805e079e60e7806790d3cc14f004f21c79063c023c821e7003c0fdc83ee40f7037720bb980ee076e41b7205b809b900dcf0f5c075c81ae43570157202b9872e032e4097208b800b90f9ce0f3807390d9c82ce00ce43a73069c029c824e402703c720e39f031c0d1c828e4047038720c39810e020e400721fd80fd903ece1bd80bd901ec8776037640bb304ec00ec87b641db00db21ad9e0ad802d90e6c83360136411b3006c0fac83d640eb036b20b59c06b03ab20d5902ac04ac805661e580e59032c86960296404b3f87160316408b010b3002c0fcc83e6607981b9905cc80e6076641b3381660266403321e980e99034cc3530153202990e4c064c812678226002643e320f1807190d8cc163006321d19068c028c82467008c0f0c838640c3034320a19808607064183204180819000cf87fa03fa40fd21be80be901f4c3bd01bd205e90cf404f4807a70f74077481ba435d015d202e9873a033a409d208e800e90fb4f07b403b486da416d006d21d69835a015a412d201681e690734e06681a690534809a071a418d302340434801a43f501f5207a9f86ea02ea407521da80da902d4c135003521ea90754035486aa705540154872a41950095208a9802a07ca41e5207281b290594f01940e94834a40a5012520129878a038a40c521a280a290114e1c280c290214820a000a43f9307e403e486f24179007921dc9f06e402e48272403903d920ec981b206b24159202c81cc90664e04c808c9006487d203d240e930da405a480d243a901a920549e094801490f2483920192434930524012487124189008920849c00903f120f8903c40dc482e2603881d8906c48162026240313fc3d101d1206881a8982a200a243913064402448222401103e120f09c0e1036120b0901840e84834260508090900848782038240c13c3410141202090e04060481026080800090ff883fc01fc437e382fc00fc43be20df005f10cf8c13e003e21ef10778037886bc7c15e005e21cf106780278823c600f01f7107b881dc06dc416e380dc075c41ae20570097100b8c3ce01ce206710d380538809c7871c031c408e2087000710fd8c1f600f621bb105d801d8876c706d802d8826c403603d620eb181ac06ac4156202b01cb10658fc0960116200b10f98079881cc61b300b310198874c034c40a63824c004c43c620e3006310d18c146004621c3106180218820c7800c07f441fa207d01bd105e8c07a03ba20dd102e804e8807470f68076881b4435a015a202d187340334409a208d000d10fa8f83d401d4436a20b5003510ea8c1aa00aa2095100a80f288394703280d288294404a038a20c5181140214400a21f900f9103c8f0dc805c880e443b201b2205918264006443d220e9006910d48e0a9002910e48832401244112300480f8883c440e2036220b11fc06203a220d1005118244004443c230708030886844142004221c11c18200822081100080ff083f8607e01be105f080f8077841bc3c0bc013c201e10f70077081b861ae00ae1017087380338409c38238003843ec20f6007610db0c16c006c21d6106b002b082587c02c03cc20e6103300d308298602601c61063081180218400c387e803e840f421ba00ba101d0c3b401b4205a104d000d087a8783a801a8435420aa002a10e50c1940094208a100500f9083c8703900d9082c8406403a420d2181480248402421e200e210310fc3440144202210e10061081086082000210fe083f001f04378382f000f043b820dc005c104e0c03803d820ec103600d6082b0780b007304198204c008c10060c3e801e8207410da005a080d070ea006a081504128002821e4183900190434820a4002410e20f831001104108200401f8107c0c0f0037020b8101c00ec08360702c004c0806043d001d02068186a002a0405021c800c810240f0440004087c041e000e021b0182c000c043a020d0005010480e01001e010700818006804140301000e0083004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x401027482ec41f621b24891ac4044165d1c3582818392c156605d3072947f5609d20493024c815a227ab0a15071f4775609d2041b050383edc368a0a188b6ac394421aa1b64896ac176c082d1cd5878e814f229ab0f9507da4635621c20f80886ac5d5428a91f55821187c522eab1d4502a7837dc1f5e1aa48aaac6ae41fb51955821187494092605630c0a83c4a24ab0bf50b1247156084613e48a2ac2cc42b2918558e0a841561db60e3b02ed814ec146e04d70c6245656172a1aa508cac28041f5e046f06fb8283c13ee054f02c7848841f011f1582748106c3a4a049307898158c08260fe30f0ac28641e360f07029d815da382b10d10200450561e6a04548c0ac13a408360a0707db86f963c4a0a1889f2c13a408360edb07ed8176c087605970283829dc3a4a0493078984396224a0a188fb2c38e416720e188db2c6e9426891365850c83a240ad1156582008108c0ad20e6905c48132417011265829783fdc1f9d14658734810ec17f5106585d1812e43f8211448dd2c39bc0ade0df707fb8153c1d1e1d4505ca83822354b0ff3078e8168c0a7914a5850082c940a4a0e0505a283e02364b0a19026882e023a4b042305b18124a324b0ad105c0444960ac61e25850983c6a2c4b1361020082a4c1db60e5702a5814dc08760e47021283f140af20b7905c0816141ca51ec582cb8115c0bb60a3b072b82cdc318b140902a544316084604928fa2c2864091205688da2c2b8c1e351345878e827f23a8b0ae9029c83ce41c311145850086d0425420f808d22c280416d20b8f07c78113c149e0e4f06fb83fdc141e050f0587827dc091e054f05678173c095e05af078783abc0ade0f6f02778163c145e0a6f02f783e04088210f90ffc8120c1d06058304ff82bfc093a053c8ffcc152425f117f98274828dc1c6e05db05ed8281c150e1599050c83f44173112f9893485de415fd14f982b283db414c910f9870a82c543af1177985ca840e4165a19788ebcc10fc2af30a050592465e625720a0102a5828dc0bb60ec7029282c942f720b050510870e22f7305250592839141c0a0f3f07ba82cfa23730e530f5cc3c6c16ae1ab9821d829da25730a010549815cc09e60e53029282c940aae0b0505108381417b60b3f02e383dd41e7e0e450e1cc38fc1dca05b10204440e614020a930592839e414420b210702828140a4a0b3f052a810fc160a0a8d0f4c815cc09e60e53072b82d5c0bb6043b07538165c146e0507053b8566414da0e4b020d82e2c0b1609ff078d837f409b60a6305894566609d20439051c828623d3304e90c4c810e414720a190a4cc4d84140d1899820082a4c3ac205db076d8281c0a8e0bc7072b83b5c1f6e0b8102a5838dc166e0bdb051d82b1c144e0ba7053682d3436d216e905458394c1f3a04728b74c13a43fc20fa5025283d341d9a0455050c82c6415a91b69820d83cac1eb60e75078d83cfc0b160f4d025287f8224d317b1072a83cfc37e20b3f07ba82a7427511ba98f38814da27530a3d029e83974170609ff0854838540a2a0b15071f810fc140a11d08854c13a42b920439051c816b414320a0705838176c147604c707a3844c4140a0b950292839e4087e0f4505c582d94094a0ea48ae4c100409d20ae90d84852241e420e7905ca810240b620a050292810fc1e8a0a8d05c582d941ee20e19028c84e240bb60edb050383a1c17020a1902668104c0b920ed889c4c13a4098e0ea70752829b4094a04cd07a38286414760b068a44c2ba41c260e3107f887dc41c311b098500815b422120a210804464262d220ea68884c2ba408120bd90278817940a491c0982098286228130a9305b984f4220130b25071282a541e891bf1850082ba426e20e210510828f40a7a0e350736811641c320e1305c183fc43ee30be307ec83b0c09851371854e875c61c0a0f208ab8c28dc1c9519718ec88115a22e30e4d052c479c6087605b68b38c2cac0bd51a71859b828ec08ad1c71821d83e5a28e30e15058a810fc3f63054d073245ec615d21ab1070c878c414aa046b05f582db41ce916b1827683faa35630a2d08588295408d60e748c58c3dc4142910b1850082ba43c620e190516864c4144211308c98c2a742861113185ca82c923c630e31054e850c416560b6d07f5450c61e42046b073a828d40bd517d1826b814ec1c7513d185798394a3ba30e4b0ae8c176c146d19d189b08389a23a30b8f07c7837dc1fee054f07878498229a30b8305588382221a30be1070882e022ea3195102e284d461c8e1d51821d814dc0a95195182a581004146e053702ed810ec1db60e4705c0815041f891f9185d1852422f230fe1028882e0227230ba70ec8c28ec166e054a8cc8c38641ee219e08f48c2fe415a9169182ed8395a35230aa5075282e2c086114918e708280415d20bcf0217828bc1bee0a0f0287827dc0a9e058f052783e0416d20f6902108578230230bcf0292440461bee0bce8ff0c3a9416960ac705ed838da3bc30a33077545786149217a08cf0c2ba40a9e0b2f070c838b417c912e189b08395a39c30bcf0dc0837dc0a9d10e185b483f241c31176187c58292a36c30edb09b0c176c3ac30a3702a5455861f0205450292445861bee09f68f30c2a4c1ce60f7307294498615d2053107908102414921fa187b8838622f430e1902ec81022274304e9020d83e8c08c60b1288d0c2da41ed2042907248386225430a010c9083da4089e0a4f05078143c0b1e0a6f0704838840a7919218500810840a420e090fa0814f224430ae907048282409620b71070c47f06140212c105b48113c149e0a0f02878163c14de0a090270838f225830a0107b082b8414120e3d0fa0c163c141e046e8da0c27dc081e0df7050782a3c171e0b4f05b483da415d20e09050483e640bb20e188fc0c160c0be60bdc8dc0c280415d2042f05178283c0a1e058f052782da41ed20f6107e4810241f320e188f80c28a4168a0b6905128293c2a03050f0517464061f020e1902078283c169d1a018200813a41db60a0705c0839fc1431) (ReplayFast.packedGroup 6 0x1f878786839241ed20a5907c783fdc099d19878f3083bac175a054a8b43c28040a9e0b4f06fb8283c179e040f08ad47c1e15260f0b0f1d82d2a260f159907894741e17b604768a83c28dc166e05db051d8281c08ae159902494701e2ff60f1302498138c1ec616fa8bfdc2a4c0b2e045702ed828ec1cae0b370abd8394a2df704e905498106c302a05db051b855ec1ca60b57021d8141c14ee1be48abdc13cc09160a4a88bdc3d8c1d1604930d388292a24f70a9307f182b6c0b660f02883dc11b4293215988bddc14a41ce91bbb82ed827ea2777169b0eddc3c4c0926041308f5446ee1526046d0acc8392c0a96050702e9810ec16ae0e528f9dc3cc41c31173b850082a3c0b1e0df70507827dc085e115a8f1dc2f4c0ab5163b82a383b1c1e4a0f648e1dc3a4c1436169b0eb983edc14ee05db021d828dc16ae0e4b0a0482c2c0a161e5a8d6dc28041d260a1b07a58132c147e05eb057783bbc1bee050f04fb828bc22b7157907c04796e1d260a1b050587e6a24b71d4502044716e152a0e9507ef4616e1ca20451052f47e6e1d260a1b026982b4c15360e9b028f82e7c3d371f1b057f45a6e08360597022b8176c14760fb7059b872d23e3704010fd582ec41f6212eb07f18280c23d61d7307db829dc0aee05db021d814ec14f60be707ed83c1c1702113502be82d0417e111eb82748106c1ec604e30f0a44bae09d20a9305898138c14320a0707038141c0bb60bdb021d8175c146e0a1705ab8392c3cc205d302de82fcc15660e028fd5c2a4c08360b95072887ccc3ae60f6307318138c1e360fe3078987d2c0ba605bd0e658176c0bae1e2b02e682b341c7e0f3f070686d323c570a930c1582acc2b960e03083a8381a30570a93072982fcc0aae056b05ed82bdc15b515cb854982acc09661113056d8385c14760ef68e65c2a4c082e0e570c9a8380a3e9704010500813a415d20a930725828dc1c6e0537059b8176c17b6043b051d83b6c140e054707338105c1cae04f705638125c174e0a190f308396408e20e7107ac82e041c7e04a5056d82c3408821b4d025983cfc1ca6043305918297415ea0e03053682ef4091a05a5021f873cc1e620e1902a782d3c1bee0a0f05e78103c2ac112f382a283e0239e70a010a61839941f020e2f02a2837dc165e04148eb9c100409d20a93020d82c4c09260fe302098280c1e360e8b0725828dc1c6e05db05ed8281c14ce0fe707bb828641cfa0f7d07c683f4c1582051d07218156a3e6704010500813a415260fb7023b829dc1cee057702ed82f6c08760a3b029d8121c08ce0be7051b811ec0b8e0527050b83f6c16ae0f4707838392c0ba60b8b0729810fc1e4a0b0d075982acc0966111305898124c08260a03050c8424c09420e01053882e841c7e1b4d079f8524c35260f510a6183e04140a11310932853e23527057d05cc8150c0a3914938556814b408e91093820082e040ae205d107b2815f40a5a05c105cc4444e09d204e302de8286409b20e028e09c2a4c0ae604f307298395c0aae0b5702ed82f6c08760597051b8285c14ee041b072583a2c1e360fe30589816f4338517638500813a415d20a93020d827fc2a86140302b9813cc1ca60e5702ab82d5c161a05db05ed810ec146e0a17028383b9c14ee0e4b059e82e5433860fe3020983c6c1432045b02c5814640926043f02e18388c15620e5f0228812e429220409059282a3c0b1e0a0506fb8283c13ee054f02278635233870f1307ae8380a3d87040105d8844d417020a1105f84530e13ee0bf706fb83fdc1c5e0f2f0732839b41429154385498165c08ae05db051d8395c166e0e4b02e98394c0ae614028fc1c2a4c15e20b950efe827fc2806057302798394c1cae055705ab8176c17b6043b02cb828dc142e0ee7053b82cf408360e4b028182c0c1eba0fe302498700e08b60f1a8a01c2bfc170616d48801c165c08ae05db051d82cdc25e91dfd8c7e8165c08ae05db051d8105c1cae0fb7059b84fd41c9518fd827482a4c08361a9d07a887ed4316a0a9907e8814641d3205d107f1810fc092605c30c5e83c6c1d160e4b051b838dc0bb60bdb072b83ddc0ab60bd30729815cc15fe0e510b1e462f61f6e0477053b8176c17b6043b051b8285c16ae0e4b07de854d22c7b0401057482a4c1d160e4b051b838dc0a6e05db05ed810ec1db604bb02a383b1c1c4e0e5707bb816ec17ae0b810792879840ab60ecb05e982c3417e60eb30559812cc09ca0e3f0da683cfc399a0a91075082bd408ea0b4d08ce837dc0a9e0b2f0c5883862233b0e2f057785ac41cc91a9d827482a4c0836194d02ed82cec1d76048705c383c5c146e0e4b02e982e2c1d1612ed078d83f8c162604e302de82c0c142e0e1705ed828ec1c0e0557077b828641ca60bcd0d76c12cc15b512ed8200813a415260477053b839dc0aee0bdb021d828ec0a760abb02e38149c142e0fdb05ab83d1c1e0e1e610a9a8394c1e4a05bd055e815cc1d660ab3025981394161a0b13024982bfc1c7e041302e18394414321b4d079f850b43c5a0a910700812423c5b04a9075482bd408ea052d05cc450b608021ccd05c08573409120fc105cc83a341bf115cd872f82c8c0972149107c482c941cf20fc08e66c128416c20f4907648397c09721a448da6c3914085a0525091a83f92329b0401027482a4c08360a0707438399c082e0e5707db84fd41c960e3705ed82a1c14ce0fe70a8683c6c1ec60b130249813f408260add07e9828641f1a0b9902a1874360b82051c8a86c100409d20a9307f183c4c16260f0307ae8138c15660a1905e683b641cc20a5c89fac2a4c083605d307458394c1e360ab307f183c0a25eb0ae7020b8395c167a1534887ac10041526057302798394c1cae04d702ed814ec14f60e3b0778817c4148205e105c0461d61fc60b12883ac2f6c142d1fb582748106c316a0fe3020982864140e0f0702ed814ec146e05770e5ac392c1d160f1a8c5ac2c4c14fa0bbd072582c0c266b12d5051b474d6179a0ada8a9ac70d41525193585598394a226b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf90c4f82c8a6da30a93027182c4c1fc61a9f097783e34313e0b3302ad4934614460fc31f288122c56a204e3058983f8c353e05cb09634ad46080204e9050c8104c16260f630d4f82f342b3e0adb180082e027ca30a930729813a41526054b051b838dc0a6e0b3702ed82f6c08760a3b05038129c082e0ed7027b8299c1fce0f770723816dc174e3f110ba883a1417660fb30242813ac45220a19020982c4c1e060f6307ac82b6c353d229182748106c1dd204e3058983f8c353e0fcd07cd829b27e2304010274838040b0a045d028e811cc1f8a0e6b025582a84353e0f03074583d8c082604fd02ad82a64143126118200813a4152635410d4f83a2c1ec60b4b0589828dc1c6e0537059b8104c0bb60bdb021d828ec09760a0702238151c1d8e0bc702538105c1cae0ed7055b83edc150e0f8705138299c1fce04b707bb816ec17f60b2707b38125c174e0a1907c68156c46820b81119082cb46b420593022e8a5841cd6047305c283e141f99296191d083e1408e60eb5025a8ae8448c20bc307218731c1cfa0ed1050182a4416c12461829582c8c6f4204fd07be83b7414060b609bd0c13a41fa20b190f484ae863eaa131f029548e8617560fcd05c2811ca6b430401027482a4c1ca60fcb02e582f2c0a660f9502d5813f41cfa0fd1058c83ff414060f251b9082f7416460fa907648298409ca0fcc9b90c10041d4205a1027283ed41f992321820082a4c14da0f6b13e08394c0b560fcb05e5814cc1f2a04fd073e83f441ffa0a03079282b9440420a0d059182f741d4205a1053a4808617520af505548111416c127c185498164c08ba28c1027e839f41da20a031d60811cc17560af507ba82cd40a560b6105e182a427583040107c28168417ba24c10faa810ac141924c18295817d4164528c182008390c0a560f7507aa82eac17320473075e83e840a05234182e8813f4143a1cc69aa0c100409d20a93020d8386c1fc612e102a582c4c146e0e37029b82cdc1cc604e302ed82f6c08760a3b050383a1c088e054705e38399c082e0ab7027b83cec1f0e0ac7051383c9c1fce0ad7025b82fec164e0f67024b82e9c14320bcd056d8567c170228810245816f41ca605b307014a20609d20a93180086ffc1c46210102c983aac24f605b30515811541ce20559070181294177a04bd081f4840615260e5307d5829741c3a0af5056483c0c14da0e710e2f8291413f205b505aa83cca60030a9302558394c1c3a105e8dffc10042efe0541026082f0416fa0b23054982f740b3a0403072983eac1db20b350c6f45dfe08020a930d5f829b42b7e05930755849ec0b660a2b022a839c41c060b230252812f417ba126f072082f54089915bf85498394c1c3a0b230c6f83eaa357f0a93055686cfc1ca60e1d0799838ac1eea0faa8d9fc1004152605930755816cc1456045505068380c16460fd5025e8390417b9103f82008477c0a820ec107d482ab40bea0ba506fc4477e24de12df02d482ea41f8112df8536811340b120bd48c6fc13a414da1c5f04fc83ccc09aa0b550b2f839c40ab20a4502da4597e1e061fb5026e83f0238bf0e2b022683be41e65105f85b5839ac14da0f3304fc83be40899159f8200811c4248e0f028f4fc3c4c1fc61dba8d4fc106c1e36054b0ae883eda313f04010212817140b420b1105c044c7e080204e9020d83f8c08260513078d828640b1a0a89053685fe4173205d105c082fe408ba0f85056a812d408e511ef8e0a8109424aa04f9022644bbe09d20a9307b182c4c08260a1907c68156c17960b330591865be382a042488b7c29cc382617af0e0b8502224df0bd102d2471be15260e5305f98395c0bb605d68bd7c2a4c265e1a9702ed8175c146e0e4b05c58174c1d161c170ab38394c15661e6707f18144c3d9e11c68997c6b3c16260fe30f6782e542c5d1e2f872882b7a2c5f0bdf07498286c1ea604d302058282c1c16050b054d83a6c0a3e0b9f05a98126c31f91ecf82d8870ea2d9f0e2d0a9b46b3e1526041b07b186f5c382e1e610bc784eec1e36051307db811dc0aee183702ed82f6c0a760a37050b83c1c1c9605d30c9a8444a2f1f04e9054983f8c1e2612eb02e183964179a183702d8839c40ab204710f1b8176c140e0e87022382f1c1c4e0e67020b82adc1f6e04f7097382b6c1c9604b3029b82cdc148a043b051d82fec174e043f0e2d87ddc1dc2185b07d582bd40b6a0a6d07d4815541f291f77850082ba41d260bdf09db83fb4083a0a1f074f816fc08fe0b7f051e83ebc08de0df705078153c0b1e153689dbc147c173e0bff07df83a4c1436040b05058142c3d351cb787498286c1e961adb029f817ac0a8a0eef0a80814922a6f0e190ea283cc408111e3785498175c146e0e4b02e9816f43c5518378893862d4146e05db0ca646f5e08360b8b0725828dc3a8e05db028983edc25d60f1b05e68100415260b8b0725828dc1c6e053702ed82f6c08760edb050383a1c0a8e0e67020b813dc158e0bd70a8682b6c1ce204710259812941702182b05e8810cc0b491a9782748106c140e0e8707338105c1f6e1617078d83d8c16261d730209865341da20a188b0bc3f8c2a1a0fb109754705e1cae055705ab8176c17b6043b051b8161c0ace0a170283829dc25ce0e4a8b73c15c414ba05028973c10041526041b074583c6c1fc6150d05898444c156614a68ab3c569c1e260fe309dd4799e09d2041b058984bac1e26112702de83d641c061e2b050b8741c1e351da785c1841922b4f0597024982a4c08360fd7051b8392c0ba617268a53c118414b918a78f61843d2214f04f302b98394a2e4f045b07c546c9e1562125a8993c153c2d0e0df702a286042224f0a93020d8392c25d605d302de8394c2a6a04b3050b8385c17b60a3b023b83bdc3a6a0f1a88e3c29ec0b2e0ef1076887ed2258f0f8d02ad4731e08020a9305cc813f4168605330e8646d1e0802114705494751e1e260fe302098511a228f04e5028183ecc0ac20a5c8923c39841db11c478ef083e2a288f0a370a838176c3ba9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb570a0487582798b1ec50e924b3161bee054f0257816bc1c320a5519224831615d209f705fb8103c1c1e0df707fb8283c0a1e0aef05d782d3c155e0beb070c8295416da17ba9f22c17ac15de0df702a7816bc1c323245851685eea448b0e93026982b4c0a3e0b9f11cc4e116179e0fcf06fb83fdc095e0eaf072a889624f0b0fe307894ee1608360a890746829b4730a059b02c582fe408693985820d83c6c14560acd022a817525d0b05230f308d7a24d0b052b1d42c106c1fc60f1b07c68156c14da0b9913028d012710b040102748106c09320a89078c8122471920b13053682e0409b62689078d83b140ab6058b07fc4a41608360fe3078d8296c1c952e0587628505415a92605820083ea417320ba105c08caa409820ec49a02c10040b160e8b0792828c4167a1b47070085b9a6ff323391ddc8ade40b2e0b9707cb8115c0bb60bdb021d828ec1db60e57027d82fec16f605f105f88fde445f20f5f1ce448be6080204e9050c8b5640ab23aa90234817d41e8204489fbcc100409d20be91cdc812047e312b798200813a41e26049314bc82fa47372048114ac4a5e608362c7907af8146c73920e5702ed829ec152e0bf1077189ba44f912c7982748286409b205f1053d839ec0af605db05ed810ec15f623d89ddcc281c0bb60a7b054b8165c146e0bf11aec8124a737304e90774892e41e260493074c82fc414f60e7b02bd8176c17b6043b057d8281c47b124b982748165c1f2e045702ed810ec14760afb05fd82dec17e20b19166448ce6080204e9141c83d7c09021f5502cb83e5c08ae05db021d828ec15f60a0705fd82dec0be22439077483a2459912439827483ec4143128399ce48395c09ae05db029d829ec0b2e0e3b14248f8a42b4d23d9853382fec1ece38d89aecc9ba41c9525d99ce48395c0aae0b571fcc8176c17b6043b04fd8119c16ce0597077d8141c14ee04931aac8e366080204e916ac83ba409c604990fea811a415ea0bc9070083984163a05dc96acc702409d1355982748106c3a4a10e494acce7241cae0b57026b8176c0876053b053d8141c1c7618a6912cc2934080a0534962cc39a43faa0b59050c4e1661e2a125512f44c16653920a00902cc16c42ec53f99872b82d5c0bb6043b02cb8141c260d33998d7682a4a47333d6904ff4f66608020a93055c816e40a021a9094ccc100409d20a930740816040a120b090729829a437760e56914cc37dc0a1e09f705178529249330a37059b8176c147604570caa4fc66080204e9026882c6417020ba102344cc66080204e9020d8d0641c36045b057182d2c1c6e05370a2382f6c08760b59027d82fec1ece0469021e81704089134198200813a40a960a37029b8176c08760afb0c0a82fec1ece0ee9024c83f7408d20e6105e44d7a626c2386892f4c7b141e2620e914d4876ea43d3041b07db858ec0b9a0f1a9374c13a408360e99053e8c3a245d304e90ab284d9259d3049307898158c16c613610c0a4c3a608b60ee29074cc9a409253f6982a68392446d13769820d83c6c1f160fb702ed83f5a46d305e3052c4f5a61d260a1b02058382c2805396982748169c1d2e0f97053682c4c0b320ee29334c8ca41e353a6985ed810dc1f153269820d8e1a40bb60a371dd48116c1695386987db813a40836049307898a6a41e362da90eea4eea615260fd7051b83adc388e0b4a96d4c2b64173637290f3883baa5353041b05ad8152c37520aea9754c2e44081136a98549846e408353aa987348bb241e2532a987d482ad417913ca9820082a4c146e053702ed810ec1cae0e47072982ae408493729820d8169c0a6e0a6d052d82d2a465305db07db4f4a614020ae907b482da40a920e490214838a432013e29820082fc40be20bb10c924e8a615d2044b070982e3c089e0df705078153c0b1e0b6f070c83e0c1ee20a0897e4c2e3414d937c99124838624f932f89021c828e4177e0e1f02cf837fc689135c982ed8281a4b930a1d05c04e726214e0a9294e4c2e441d220f8090e4c29a409262ec98e3882fea6d9304e91064817a417d20fe902718c32279930f1102b44b32608d20569057a82f2271930e890544814aa619324891a444832608020a9319a4817b417da0a5307f78d52266933d491c4484e827a930bbf070f8d2226a930abf073f82c04150238890f4f8d9240a2635889b24cc22416260be702098176c340122498235828b40a5205749a24c13a414321dd105034a1261cc610c49824c28041f22059107c04be2609d2041b10c483e8c1c3e059f05df83dfc1ffe34889ac4c392c266a0e029cc4c7d9415d1298987ba82a3414d9218992448da24511227089b44c3ffc55112689854283c141f992a899c4484e840b3e0bbf1a844b22632e235089a44ce2246a11248994448c22271132109022b4a22652120fe69844c100415260eed05f6839f26e130a43059149c26080204e902a882d441ef9230985ca812e43f2211309a84c7a7c5c1205df08b74a42617b60e3707254842614760b3707254b82625c213510a4c8c8240bbe3bb09904c100409d20a93020d82cb4155a05df0ce886d844c22054b07fa813d417ea0ef5051b838dc0a6e05db05ed810ec1d0e0417076b82adc1f6e04f705438299c1fce04b707bb83d9c092e2a71078d83a2c1ec60b1302ad8104c17560a1911a082e044ae20ac502c2815841ca60bcb029987e041645257185498f9c417960e53022e811ca7ce30a93029582c8c1666041105e24a9c6080204e907f182b6c16260e630271828642b3e0b81059183eac16220a1d02ce87e0277630401027482a4c33a21b6113088152c146e0e37029b82cdc0bb60bdb021d828ec140e0e87020b813dc150e0f8707938299c1fce0ad707bb8391c092e0ba712688bf441ca63c31050c8138c16260fe30d4f83a2c1f1a055b11a082e040b0a0fc502e28705408220b230e63810ac1fa20ff89e18c2a4c08260b1307b186a7c179a159f056d82ecc2ea12fd18200813a4091636d1050c8104c16260f63073186a7c179a0a6d0acf847bc1702) (ReplayFast.packedGroup 6 0xbf50206817d415ea27dd024983c4c517a0a730ea38152a517b0e93026982b4c0a3e0b9f02ef83dfc1e7e0b3f1f1e82bfc08d60aa305ca859c415de3a2506fb827dc60913e3d9fee898f4681a3318931ec926432aa28490e928152c0bb60bbb026382d9c2b4e2c8d1ecc8d032407b0ee910ba4ff766fba2ce9198c4df7609e6318c93eec2a4c0b2e0f97022b8176c08760a3b050382b9c082e0e57027b83d9c17ae0b3702a58392c14e605d3166e83e4c591a0bf2966ec177c1526340d072982acc72b930dd87498286c1416050b054d83a6c172a0f3f11228394417160e8b0da6887a41c7d395d82748f97408262175050c4f9761c06339909dd82cf24cbb23f51da68a8b415fe0bdf07f98100415260af119768a27415da05ed05f68107c153e0ebf02bf82c041502249d05ca83944593a059707cb8176c08760fbb020b82fec1c06050307348104c431a3aa5028a8d2b2593b1e9f177a829fa493b0f1507798152a513b346d020082a4c0b2e0b9707cb8176c17b6043b07dd8281c1c4e0e6705738105c1cae0a6707f382fec0ad20e6918f683ae417720501024082e4c08a604c50274829744bda3aa5050c8f9d41d120499058c814541e5a051d0b7382ed4167a0aab1fe6813f24bdb04e905ac815641e0531ed8549879844f9a0a4b0775888b4146604ab07294cbb61f7e04c505ca839441efe05df1a368165c1f2e05db021d83eec082e0e5707db82fec1cd204a31e3682ffc09fe0e93050d82c341416050b028f82e7c1e7e1b4d1b6a838fc13fe051518d64f1b615920ec912964d1b609260f13020983f8c3baa05db04fd839a44dea0e07058383c1c7d9a0bdb051d814ec08f60a1702f3815dc779931ad820082a4c0a960e4b02e9871bc17160e8b09fa83acc174221e910c64d2b60b2e0f97052b8176c0876053b07dd8105c1f6e0bfb07d38140c1c0629050734829b41e9a218c9296c100409d2059707cb8176c08760edb050382fec3e8a0b809516c3adc6b922ff49116c106c0b2e0f9702ed810ec1f6e05b7078d8166c330d3fcd820d87a7c1d163d7493e6c798415d53bcd82008106c1fc61e9f078d82cf408b60503072582e840a2a049502b84fb3608020a93020d8281c1c0e0f0702ed82f6c0a7609fb02cb8159c0aee0e6902498398414ba0ab31ba6c3f8c38060a4a9da6c10044b1a0a07028383c1c0bb6043b029d83dec13f6042705b38165c1fb6057702b4839a4591a0493078987f54409a340d021e83f740b820e6105c04813608020a93055c82ee40a02041b07f187d541e360449072d82e6c1da9258d92068b2340bbe2e8c98c6c12546ff1218d8274815640ae12e8d85498a234681a0f13021e83f7414960e331c864b23608020a930776817b40bb9288d85498106c681a043d07ee8152c14960b1507198e434092626f5023e8116c74d20dfa9c86c10040b2e0b9707cb8b9d40bb60bdb021d83b6c14ce0bfb02b48b1d40b820b1c9a06c13cc4bb1240d87b38139c08760a3b07cb83fec7de92ff582db82edc0876053b07cb8101c7de923f5851b814dc166e05db021d828ec140e0bfb022b8fbd64dea0f12977ac3c8c6da936f59e3a87f524deb2c5902744ebd609620e4d02f187e1c22e2305908b083d3a49eb0e93050d8102c0a161fb0907ac3a4c14360a0b028584f524eeb0e9d07904edd60b2a0f3102324cdd63aa2049691bac3ac47ed13d7593348165a5aeb054b1abac2cdc147604570ea34a5d615363175874d8891242eb0af11f3ac14644f692e7582cb83e5c0bb6043b076d8281c17f622e89e3ac5e4408012c758200839a4087a0e6112e44a1d6140205950704828240a6237b585b883e024f6b0b0d1af282bd41ffe0a1b146a8177c43aa2fd5054d83a6c448a36b50bd78b8243d3d36b5820082a4c0836059705cb8115c14ae05db05ed828ec0a760fbb05e38389c1cae0fb7027b83e1c144e04b707bb82cdc1f4e054b121a877541e360f8d0f83829b41ca6388907a6812cc1d660e8b0801815c41c020ec91dc285352486b0a93056683f8c7112339902e9871ba5fab1d250e2a8165c172e0f9702ed82f6c08760a07028b82c5c0b760bfb02218a99243ab35a502918fe94514936d59b5282e0c1f5e046f06fb8283c0a9e058f0ea28382416621194946ac177c798a10550e0a87b1476aa05231f524ed5609d23b95027182c4c582a1409057982dcc1cae055705ab8176c17b6043b05dd827ec090e0a47075383cdc16ee3be5023d83bec0b8e0567050b82d1c1dce0a77078c83a344d093b958200813a4442a05db05dd827ec090e0b8705238109c1d4e0f3705bb8758428120af305b98155c16ae0f5705ed810ec1476047b077d8171c154e0567050b82d1c1dce0a7707e382cf4710a0fa9076482e046c2a3e150296816641f1a3a851cb44f85614da0f4d0b734d8561456052b07c683de45c0a0a6c910ac395c28122c1582a5810040a6e043b072383f1432de0e8505428f2a415f20b809df2c106c1d4e0a6d026d8fb141d1615709af2c128c1f7e0bff020d89c9416360e1b02ef883940bea0aff072883a4c09a60ad3028f82e7c1e7e0b3f023582e546c4920e598328165c14ae05db029d83e9c1d260a1b057f8282c0a16051f05cf83cfc172a0e510da68bf141c7e0b0502e68bf2443d12a6582008108c16c60e891174887241e860b41075083c4260cb22450271861d27f4b04e9020d8d6941e2604931af48136c0b321e610c84829b26b4b0597022b8176c14760e57059b89a927d4b0ef30c2a8e1626d4b0b830e6a49a963cc2054a9d52c165c1f2e05db021d82bec0b760bfb05e483c441cd128a5820d8148c081a0493174282b8c3d71272591e283ffc1d2604d305698147c173e0aff079f811ac1ca20b9517e282d14644a36258595817ac744b0aef114c83bba644b0a010574883141f020a9d14128b3141f5d2825829e82e0c13fe169b1a844bf1615d2052505e7837dc0a9e05af1be448f1615d20e93050d83d2c09960acb058f83e7c7c8a04be9f62c106c1e360fb7053b8176c0876)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x439051c8387c0b3e0a189b49c124c1e26329302b18b24a65271c131a4982b8c59270fe31b544d24e0836347d07714e24e46260bad07d68387c0b3e054b059b828ec08ae13a105df8b5d246270dff05df82a4c6c860e15028a82c54092a046d07968cb8c0b260fbf1a0983c340b3e0e1f0e038114451c5341393f18397c1c3e37e3112182fec087605370abd4df8e737a29a293f1c397c1c3e059f1aba8b78c1e160a4a96f1c106c534605db04fd82a5c0b2e0493078987d541fc60ee3078d855546de932e390d1845ec1c3e2063163183c341f7e28e3825c82e7c09fe051f050083a4c46c60fb9023c83b7c5c452363825182ffc087e0a0107498286c0a1609ff071f82ac47a522b7d05c7839240a920df704fb84bcc7b052c63872f8100409d2041b17d18ae8c638520638770811444b452fa38200813a4083631bd15d1c14241612224310e482fec08b6278292d1c397c0b3e31bc94d1c3b6c78ea31bc90d1c870c1e7a0b9f19918387c080204e9020d8ac8c1e020419112183c7c533209fb02ed83eec082e0fb7027b815c424f60f1a9591ca70c1cbd3323850083a4c1e1a2c2307dc811e417de04df076f812e408a22e2385128128c179e0a2f06fb8143c0a9e0a4f19c14b08e1f7e04b9027f811440a3e0bfd05ff83a4c1436040b0285810fc1c7e0ea31e9483e3c74520ff70798814bc28e129c398de8c70e6f7a3c7490e1c106c7e862cc3051b82cdc0bb60a3b07db8115c4f0a0f1a9661c930c6ed20a4a9261cc30c0bb60fd715214c30e09ee0fe3056d4fd0e08362d43052583e2c6ed2043705ad82f6c172e0f1296a1c106c146e0b3702ed828ec1f6e0457078d82d6c1e253643870f8167c20f62d749521c106c1c3617609121c100409d205090584829a41e3d384385e783f3c1bee0ff71ec1814bc0a9a3b7493c1c10ec0a6e0a4a95c1c138c1731338388d082ba247070e83083d4f60e15d2054f0cc84d60e0bbe0a0107498286c1ea6040b05058382c0a160e9b070f8167c0aa60b53024d8e1f429223d2905c783e3c089e0df707fb8283c13ee054f078783b3c1ede058f14fe86d842722054b051b8176c15ce0417059e8a00c167e380307c0814143e020a25079f8151453120f4d071f4e00e166225fc9401c280415d20b491d7a82cac1c3233fd07c082cc47df933fd891082dc408120afd077e82b0a4bfb2ea902d88bbf253fb0a7302f9881643f053efd874e875c25dfb0401022082e04173a0502957eccdd45aea0a6b1b844f3f61f5e046f06fb8283c13ee054f02c78ddf241fb2d7507118b22470f9377d85748382450ea1f3a95bec280415d20f6905c783e3c089e0df707fb8283c13ee054f07878133c0b1e237502048386416e20f81050289dd258fb0f75022a4d1f608b60e4a923ec388c40f9387d94ba8286a50fb3175050d4c1f608260ed8903ecd034739217d11e3a4def608360edb07ed8176c08760597051b829dc0926374d07894e6f60bb605970f4f4c6f64cba0b7505d682cb4155a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb2b02028e11422612ff385c18534479fa0e3d02ae85cea67e7247d16f948fce1dc231bd072f4b7ce16ba38929af9c2ca445e60b5d1c49815cc1e1a1c07028f813fc08a20fbf025c82e7c46c522f38c2d8147c1f7e0aff05ff83fcc1e1a2eb3027f82e7c14020e93050d8102c14160e0b028582d4c09360aff021f838fc369a0ba30ed388c2409720f3f0a48827fc1cf204050502814943d3e0b3f0582815140b2e0b9707c0869140bb60bdb04fb83d24178e0e270513837dc08ea0b8f057783cac1ed205eb078483b2c4f252eb387498286c1da604cb07cf83bfc17461cb69e59cdb246a120e8b02458165c38de05db1169482ce672623829f99c2ba41cbe050d17a98f4a4171e0f8f0227837dc1fee0a0f02a782cbc0a5e058f1bbe8e8cc1ee20ff1127a8386274670ae90b67883d2646734330f4f83e5c78da14649a19c100409d21e9f02cb82e5c1f2e05db05ed810ec1db60a07074382a1c17f621d3056483ca41d420a19142981744570521d38200813a414d20e41054482e0414320aa1183e48b4e09d2203d02748106c140e0fb7027b8605414322b93078d4bd4e13ee040f06fb8283c171e0b4f1cc48f4a27aa70e2317294b54e14020ae911ba82ac4364e2b7d070c815246f692e539c49815cc09e639c9072b82d5c0bb6043b054b8165c146e05071cc94a14e08020b81076d8176c1d7609fb1e6449e4e1faa2c7d021a4ae4e179a339899c9c106c68920e8b08dd83c6c1fc633989cc9c13a46d26) (ReplayFast.packedGroup 3 0x43e9b65c704c53f926cb857f829ac699620fd05398a1f4098a3cb29a65c397c1e1a287d025c8294455fa0a73026282e543f222f89029285ebc160a0597102585a6a6a970439051c812b41efe059f0acc8281c1c0e050707838176c17b6043b029d828dc15ee0b5702bb8c12c4166387c9825ce7240a95204b82ed813dc486a30dc9bc5c28041d260e15028a82c541e2a0495079683ab4175a388b07dc811e414f20bef024f8137c1dbe0b5f02af8e10c49161e2f02288cfcc08bd248b858682892711735f311f9813fc0a3e0fbf072f8cfcc15fe0e5f058683a4c14360ff314858132c1f3e0aa30e5b4a42e17fe0b9f07498286c1416050b021f838fc369a1327079f8751415462ff304ff8c8cc167e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58f14954fcae14020ae9087c814940a8a173b07c0827dc17ee0df707fb838bc1e5e292b94e587e847465212b87118397c09723f329b15c11441ca20e5f071182bfa6457354b136582d747aa60e5f022883c34097236cb16f98170c7a522f5305c783e3c089e0df707fb8283c0a9e04cf02c78b224639529cb8798893d2639709ff05ca8b54c6b06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbbf07bf837fc1ffe0b53024d82a0c15d2322b070a81454162a046d1bc5838fc087e05c31b1582c3442560aff07f984c9c7e560bcf07e7810bc1bee0ff7050782cbc0a5e) (ReplayFast.packedGroup 0 0xe93050d83d4c09a60ad302058282c1c16050b054d83a6c1c3e051f02cf82e7c0bbe)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 117 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 117 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 117 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 110, 113, 128, 145, 169, 193, 213, 215, 235, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 117 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 235 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h235 : (2 ^ 235 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h106, h110, h113, h128, h145, h169, h193, h213, h215, h235, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 235/2=117 by decide, show 235%2=1 by decide] at ek; simp [b117] at ek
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b117 : CertH5.Sinz.extAssign p w 117 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (52, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 52 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b64 b72 b84 b96 b106 b107 b117 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7ff03ff40ffa1bfc0bfd01fec3bf81bfa05fd0cfe04fee01fc1efd077e81bf06bf415fb017e0e7e833f409f811fbc01f83efa0f7d03be0dbe82d160b7c037d0ebe835f015f704be00be815143cf8128b00a2073e879141c880cfbe1a7c0a7d013e871f031f408fb043e003e87ef41f78148b809101ef4388a0c441bbd05dec07783b7a0dbd02de04def00de0f5e83af40d78357a0abd80af072f4197a04bc08bdc0088017a1f3d079e039ec3678167a033d0e9e069efc1f080a7a093d009e0f1e838f6063c1a3d051e808f070f7061e0dc2810f41078007a1fdd876103f740fba1bdc0bdde03dc0d850eee8377017740b0b04ee00ee826143db81dbb81b70061435ba1e840add80b70737419ba04dc08ddf0342006e87d741eb80eba1b5d82d700d743aba1a840d5dc15080aba095d00ae0f2e83976065c1a5d052e809707177831703214090a045c085d002ec3f381f3a079d0dce05cee039c1d9d06ce816702676019c08850f4e83a701a77f0d4e004287c141538053a1c9d832701274113a009c1f1dc1e380e3a1b1d0d82058282c760304031d0e8e8347014778247004743c3a0e1c061d0d0ec1438043a1d050e0e060ee041c081d000e87fb03fb607ec1bed05f680fb077b7c1bd80bda0d0502820cf6827b6090401ed0f7683bb01bb70d76057680bb439d819da04ed823b003b43eda01040f6de076c1b6d05b6878100db41c0b0eb606b6815b412d802db8181068143cda0e6c066d82810081434da1c040a6df809b071b418da046c086d0036c1808080a08050fd60002e0fac1ff907fc81fe01eb4375b0dfc05fc82eb407583b5bc07f03bf20df902fc06d6867e609f805ad04d687be03be700d6037c87ab435f015f3017c0e7c833e409f01d5be06ac1aad047c803e07de4155b015607bc872b419580ef3812b06de4115a0b780379875e035e40af209780179e1e780e79033c869e029e404f30e3c063c811e410f000f387ee03ee40f7200ac1bb982ee00ee43e5a1db80db9fe05b809b900dc87ae03ae41e5b035c0d5c82ae40e580573872e032e4097208b800b90f9cc1e700e721b39059c0d96f019c0e9c82cb41a700a72032d874b024e402721e380e39c0c7034720a39011c0696c387018720439041c001cf87f603f640fb21bd80bd901ecc0a583bb20dd902ec04ece092c01d90096878b07b641db3036c0d6c82b641c5805b3c0c5839b20cd9026c046c803661f580f590d1681d606d67051605ac80d643ab01ab302ac04ac805643cb01cb3f032c0d2c8296404b038b20c5981160216400b21f980f99c0f30045a1b9905cc01cc876660d9805990e1682660066787a603a640d321a980a99014cc393019320499044c004ce0c2c1f19078c810b020b6002c1fcd038c86c600c67c1f980f9a1bcd0e8c068c81466091801190f0c838602f3701e60ee6837340b98139a01cd87b303b340d9a1acc0219e0acc02cd0e66870603064199b020c040c800643fd01fd381fa01334119a00cc1f4d83d301d34369a1be80be9fc169807d2034d0ef40ea6837a605e819e904f48353007a702a604a6805343c981c9a064d87ba03ba40dd21ae80ae9e02e81ce90d268293033a4049b0e26062681134109809d3823a0013401d21f8c1f6983da01da41f1a1b680b69f01b403c6875a41ad0371a0b8d80e3076341b1a05680969c02d03cd20e6902c604c6806361e8c0e8d034686a302a3780a3019a434d20a6802690e34c18d008d208690dd40e46e0c8c048d0446802307c360ba803a90ed483c3036a7e05a809a900d487aa03aa40d5303860d8682c3406183a1b834301434121a1aa80aa90154c3950195204a904540086f0f060706818343418141a020d8703030340152040c1f29c1e500e521b2905940194c3a501a52080d00060ffaf83fd014a40fea1bf40bf501fac3be834520a2906fa02fae02281c290cfa830a027d601f404290414800a07f2783f201f243dea0ef406f50d7ac379017920af5017a0e7ae0cf403c90ee48372013d605c808f5007a827207dd7fc03903d920ec903640d6482b2602c81cc907ba81dd06dd705ba01ba8332409903aea08c9835d015d401921f480975e0f48017503a486d202d2406930ea406a481524129002938792079d41cea06741a75829d009d438ea0c740475f0324043a801d434903f6a0fb581ed06ed4176a03b41db5c1b68149202490e24062481126084800490fc4816d026d7806d03e240f121b880b890f5ac1d680d6a1ab5055a015ae03881d8906c4872d016260cb4098900c487a203a27e068804b5045a802d02a2405130f9a079a87224191009138222002243e1207340f090384c3610161203090e840684f02840d9a82cd4121002121e09838200cd43a6a06081a09c141004120d350e040604c0810101205350004049af804d078d43fe20e3406350d1ac1fe00fe21bf105f801f8e1df00a35011a837c070d4186b02f8021a867c4106813e3c03e03de2003507780fea83f5607d406f10dea82f500f570eea06ea86bc415e005e30e780678813c40ba813abf807507b541daa06d408f10d6ac01e015aa1f71016a0e6ae07701b7105b880dc075c41ae302b804b8805c43ce01ce3c0ce019aa04d50d38046a829c602701c710638811c021c700380fd883ec40f6001ab0faa0dd883d5417600763e1db00db103aa816c026c403630f58075886d5416a806ab8755035540aaa095401550f2ac0d6035620ab1072a032af0d2a0e58832c4096011620a55802c07cc404aa0f300731c3660166203310e2a0e98c18a808aa0855002a0698fc0a6012621f9500980f18838c606301a3107ca828c008c703ca0dca82e54386018620395876503654106200301fd1e0fd007d10de882f400f440b2b04ca0ee88374403280ba38274007443da20ed006d186b402b443d2a02d01cd1f06680268823441d2801a21f5183d401d4436a206941a95c152816a203510ea806a8c0528392a0551064a04a8f00a80f28812541ca0112a065186940294404a21c500095c3e281e2a071506280228c10a000a21f910d8a058aff07c8018a81e443720172203918764036443a2a0d140591c13200a2a091500c8008a87a460e901e15034886a40385782a400a440c2a1c900c910248c112001221a150f880788e0a1402150e0a830501056071008150d8882c400c47c00283a220d110ff20288824460fe407e5008887840384703080d0886f94142004221c11830401044102200101fe1e0be40fe103f086f802f8407c301f20ef2877841bc01bcb81780179413c219e401e187b803b840dc21ae00ae1f827900b8439c20ce004e100f2c11c001c21f6107b003b0e1b600b6101b08758035843dcb0772037286b9415c805cbc39c819ca04e5047202b0803961f640f6503b286d902d9701b20eb28258402c03cc3073006b28198434c014c3e02601c6102b282590059418c302300430801843f401f4381e806e84174203a01da106d0c3cc81cca05a103320d32f04d000d087a8414c81d4206a180990719418ca0aa002a1c39401942046504320032c3f48094208a107d20050fe07a41f21079086e902e94074b0d90059080c843a401a438148076941b4a05a409a500d2c3d481242012107520f10f071003528188434401442022187080308408421aa40aa5c1040054a1ca500100fe0c1f800f821bc1065205e0f80f0077041b8205c009c100e0c3d801d821ac105600252e02c01cc10660822901304014b0460006087d043e481e4bc0e481e821b25059203a080c961d241b4105a080d007507069202928249402481a8302a00f12838940c48344bf04a000a0828941c80044a1c258309010940c821a400a41c0480104a1c410620022082106002400410fe283f107e0781f103e04378a07801b8105c0c07003b020d8102c004c0e0bc401810f4083a001a061a800a81014080f107207c19000902088100400f8083c0607001b01058080c007407068002808240402003b8b06e202e28271403883d8bc1d880d8a1ac50f00056283806060002c50e62833106807050001008131438001803046200628100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1da705d385e9c108e0a470f2387e1c158e0d270eb38329c178e099715748350412420b310ec082ec43f622fc90670877443d92165d0b848b8a255d30801061482d042da21d8105d8875843e6209c90ab487dc47f913f69865c879e43f3e0a730ef24eda62f7a2d4895b4c5f443e9a08d30bfd87fec100e172b045582aac3c7608bb0ecd828ec163a0b2d0ed6831b414da1e849134c29443da2372915484d1a657621e849234cf1c41a81386985d885f4464221e449034c300412f215791f404dea62ad216350ec24eea618020a43051c858e47b530d4116d4c308c6b530b470ba382d5a73530c01061482d4c2d061ff90ed382e9c2f4e084705238791c3f0e0ac706938759c118e0ca705e38265c6c520d4105988b4a26e5316df0ffd82e4c11561d9b0f4248ca62b8e3d2984238795a5a530bb10fd88bf2413a21dd10ab4859742b122e29844e829826c530c01061482d4c2d0616d113f082ec410e20a21065887cc42cba15690b768ff262c6a1de897e4c30a417621dc504e88af263b6a156899e4c200418860b2b0ebd87604659216c304c98334c4f620807065182aac14760b2d0f90832b2659317b916a848b2618862d510ab18234c165a08070555828ea6193172b0ebd4832611561e5a9fa4c766c11561ffb046949d2610020945065082d1266930c85054282e4c19a12d49862189a2413c61de30ff185b0c3af60b7b0b95822ac18d6159b0b2d85e6c68923c498b028b12662a235089a24c32e46ca2080105218d42461121e050eac8a244183e15790f3c8308c3f3e1639049c833bc193e1fc5064282a143e2a0b9305d282b0419a1268985218f0c447620cef0fe28d0246a121e050ffc85d8c511324811844c300418521e570aab82d5c108e1e470ba38571c184e172705a38c8226a130c0106148769c2f4e1fa704238791c1a8e1f87069382f1c3c4e320986a085f243f9217c11d184d02618020a430eac89ec413260b931a38883c4197222f10611834e412720d41064f87e1c108e0c270be485c245aa208d3060f85fec3cf2172b0fcf8256c3e2a15e49178c310c10c615790b618307c71e30b7b045585e6c512120f186008310c1486367106118218c2d861d7b0b95831ac2b360c85066882d041a821f8704238e5845ce31da70b024d9c618020a43069c8268c1a8216051e38c7e1c58e308470ed34d1c618021e5705ab8211c2e8e0c2705a387f2418420d4093d8c2a1419a62bb18ecd822ac3ff523b186008290c5bc23d311398828e42c720c3906a08308c193e1f8704238309c2f921fc90b8487dc4496222309a58c2c8c181524b1865c82de43f3e1f150af28ad8412b6172b0b2d49cc614861e050ffc85d8c54620c229e98c300418521e570aab82d5c108e1e470ba38571c184e172705a38cb82746317f112704a8c614861ea31470488c61a2616049e18c30a4148631511c688bd442f8a1fc5060f833bc12f20b310ffc858141762163904e88561445a20847061385f242b121569059385c9c148e1e4705b38555c138a0b63061148b4618520d270eb38d3462ad21db50b624e346178e1e470b13883463f1217c89fa8c5cac12b52f5199a88e5842c0927518fe48795c56a3084706134cd461972235184bc8307c5aa308d304a285fec2e560b9a94a8c88443af531518ed38d1047ca3084706934b94618720c9e9b28c32e412f22891060f4a94618020a430be287f14183e0cef16f08ce441a820b470ba382d5c7c2237918f02858142c722b918abc8308a67230c2904bc82cc42c0a0bb11f08827443cae155704238791c184e17270be48ea462b1215689548c5b443da20cef0b6f87f147a8134918fcf87c5412720c9e9448c5f141289309186008571c178e3d0104238791c3f0e1e570b1385e9c7c2217c90fe48581418421fa106a04c4462f2617529088c5de418453e1185218224c16260c229308c217471013a11910882caa54233c111908c2e6c4423172b16084f0462fa224109608c5fec11a53411851185b0a48230b3105a28307a50230d411808c25e42c092011842387e1a7fc30c430af185f8c2d8527e1861485b443c420bb10bf887cc42ad12de18600830a43b4e17a70fd38211c3c8e0d470fc38349c178e1e271a208cb862f921fc906a085fc42da224e18ab482464176128e19cb08781462820ba70b6882824148e08c70f104ad863ab20c3905d28327a7ac308290545875f416fa17829cb0c30a4148609550f4787abc2ebe09df05ef8344c3e260c230f2b8555c108e1e47061385c9c50c317c90fe482e247f4308090ab44be8610520a8b0bc587e2c2b512ba1841482afc19be15a89ed0c30044d421fc90b138789c3c8e0d4705e38785c10e208210ad649a86180217c10510821c47d8215ac9e50c300418520a430b4185f24184e16270f138249c108e1e4706a385d1c3f0e0b97052b8795c178e1fa705eb835043c0a16050fe0834e410e20bb1061182b8c2dc60b3d044585c64193a092b054149086185208710fd8857441a6215689fe0c30044b8217c90b138789c3c8e0d4705e38785c3f6217a104d64970618021da1043087ec4135a3ec185e38791c2c2d36c1852185c4c12260c229560c30042b8e0c270fd8876842f9134c18fc38591c108e1e470ae38309c2e4e2f418be487f244e830c29043887ec43dd209190ab44f506173a0b9306694d50614ba0c4d0ad64e5062f3a16130f964c50618020a431ec08211c3f0e0d270f2b8350468821e051e20c7c4c58830d1306114d10618020c290bd387e9c3c8e0d4705e38789c2f921fc90ed08562417621ee90ab44f60618020c270ed385f243c0a1ff9068987e847d03268106a04ba063c4e368186a387e9a4d030a430fc382d1c108e17470ed382d5c69031e051240c7c4c184538818600830a43f6208710b98822c43da215d11d80c35042ad216471180c791c2e4d3d0185218571c178e08470f238795c2f4e1e050ffc85d8c11260c229300c300418521f91042882ec2440308290677877bc2b5134018400820a416560beb0ec0878fc2b51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a4d840985b0a649b0cb906928b432789b1fc91626c28241a81344d944882e6c709b258d0fa94a136184e0927042385d1c2fae0bd71d3c823cc11152b8d861485f243f921d890bf8855a26b1b0b890ab4496362e5617fa9cc6c884412b5298d9b86833ba631b0a5d10c6c774410e13e8d865887ec25d1b15610470876024d1b3c8d04fc8aa361936328d85558201c11a53c8d8469820042ff608070b9582aac16560c9b0ec0823043bf1370d85c98d1a47a813b0d860487f243c420a2705238231a5a1b08f910aa8324c18020a4314aa88dd471ea3cf5064f8bbd47a021e050ece8769c174e1fa704238291c1a8e1f870f2b85f5c15ce1dd706118b4942b9e2351064a835043f3e1e791d3c826cc183e0b0b1c34828542f821764977ac756461ea093904238571c3b3a23d5116a4f3d63d2a1f150ae78c5943f3d38f5852187b0c4a2930f58fc3894547eeb0c01069c824e41a820c9f0ebc87c543f3d23758521886d445e235b50eac8b1d42b8e0bc704238791c3cae17d70aeb8308c74f217a30fde8322a78eb172b053d4b1d63b3a235119528eea42b9e0cef0b4c89ec42eea0b930f6d85b7c11560a5d0ecd821c414a20c849adac78143b3a3d250ae785a64570921b585218288c616a1e050ed38f494108e15cf0f2b85a64184617750abc85b6c7eca0c1e985ac300414861d59131a8571c178e08470f2387e1c3cae1617061185de42dc60d41051c8588419de16ad04c9856744f61263586008290c3b3a23d50abc85de415c60c1f1c3487f041a821f870b238211c3c8e1ed7041b8e9e43f7a088a99eacfd442db523d585218308c16ae174705a38cd5414ba16df0f498334c4f6217fb067785cac77520b9b1b2848b5614860c39049c833bc4f620b930b6f88bc414ba0c231ad48cd526eab09390f1c8ed5618462b558bbc8350266ab0c010fd8821c417420d410b68889a419dd2955860089954185121558600830a413c63d95132ac5f143f8a0c1f0677825e42af23ba91e80878143b4e0ba704238291c3f0e0d270f33835042da20bb10f98823146f513d959dd28e654183d35958542830e419dd399586008290c4dca25150f618288c6a4a172b0bfd8f4542b9e0c950f4a87e7c193e1d79049c826cc3c0a26810ece82e9c1a821f53052382534152617570fd14f4567a4a31651a48878124a2b0c0105218df942b9e3d2504be8c59446ca1e050fcf85de415c61f15064f878e41a8224158fc38591c108e1e470f6b820dc5fcb3a7904454df9618020a43064a87a543f3e0c9f0ebc82de418461e5705ab8211c2e8e1da705a3878143c720d409372c310c7cca16230f118348c51ca15cf0b4c85dd47eca16da9472cf4943c0a37651fb2c5cac173628909bb2c566c2cb60a850bd28b94419dd236586008290c654a3565861187e843cae296595a885f2262cb1d7905bc8ca927ccb35250b9585b6c3df617750b4c8573c58ca38f11ff04b19618861e1304318318c654a09450ebc87e6c3f3e0aab0ead87792774b0c430f3c825e42af21f9f19528573c2d320c950bba85b6c2e56095b0ebd8241c3bca3fe106318fda2654b0c0105218f49412fa1e0518448308c1a7217a306a087e1c2c8e08470f2387b5c106e33259d3c8322a464b16d10ec24f49612fa2c489692c21f458913525862182e6c3af616c30b3182512424b0c43066f85e7476d215cf0b4c87af44d722445060f8b7143bc61fe30b61875ec16f6172b045585b6c3e36179b0bba83254678b094513a4859e27b8b0cb914484b716670a177510e2833bc6e8a0cb916a848716698a3f4911088200418861d7b19e485b0c45921dc10f6083212698b0993066989ec42ff609d90b958cf227e8b1d6117a2c33843b0137458614832543d2a1f9f064f830e4106a1ff90ed382e9c2f4e084705238791c1a4e0c670beb8799c17ce17051d3c87614181a09d104da855a2488b2279157c8cb6414860cef1c4287fe42c0a09a316c28ae162eea33858aed88e162d560c0704694b61618020a430f4a8327c3c720d1306118255c2aae0b5705238791c2e8e0b67053382d1c160a0d4105988a7e2710b0c01061482d4c2d061da70bd38211c3c8e1f8706938319c3ace17d705e382f9c132e0b0514fc8a84419621f3115b4835042ad20b411134821c42cba1fad1bfc85dd4192a1e950fcf8327c3d6a0c351d3c830326ff30c430b6d87b6c2e5608ab0ebd829ac3b3616c306688264c3d0929f98b6287ad43f3e08d3064a8301c2eea3af98b558576a55f30c2906218278c3bc61fe30b0285b0c3b4e17a70ebd8211c3c8e172b06938319c2fae0be70b6d85dd4192a1e950fcf8327c3d6a3a790606820d4186a0b051b3cc55a43e6222d09d3cc5a2c1a56092b0fa5489e610020cb90f3c87e7c192a17750b6d87b6c13b6172b045582aac1656095b0ecd827ac147615e506448760419c209c904e082b042b820c8506568dc6419dd26b9852185f143f8a0c1f06778cb6412f215791dd4881a42da233390ae382f1c108e1e470f2b85e9c69012b398bec82e9266730c29052182d4c2d060bb10438832c43e6208c516ec8211c1a4e0d170f2b855a42f5a0c230b1a876143cce09670ab38291c3c8e174705d387a5c198e08970f02859742d461ea30f10827a43fd92dd986148290c3b4e16670f0285e143b0a16a30b1a8308c2ad23ad991808555a55b3081d0b2e4cb6654b238d90ffc858142c720d131f4c4e36618020c2905a985a0c3b4e17a704238791c3f0e0ac706938759c178e099706a082cc417621fb117e48774413a2165d0ab48227418920a60952cc30a416a61683051c85b443ff21da705d385e9c108e0a470f238349c118e1e6705e38265c17620871065887cc42cba15690b1a831143dda1e090f104fa6614860c2311948ea624d3308470ae34ea6618520a4306118eea412ae155705988291c3c8e0bb105b385c9c13a215851a684dc6610020c01062182d4c2d0609e30ef187f8c182616c30ebd82dec11f6172b0455826ac2dd60a7b0aad8341c3d5608430b7e8fda42c0a) (ReplayFast.packedGroup 6 0x350306a04eb8e61c62ce30b9782c3c2b6e2f629671c87f464c60c8f065787edc5ec530e38f0f887f464c60a5e97b1c300472c61f1f0bb78eea43c0a268105d383504148e16d110d14e58e43fa32631d518757c11de2edd1dd485e343c0a39a30fb64c98e105230431221829443ada0b69183183254199130638ade82374106617330f8a87f941a6a15c50eb38211c2b8e1ed71ad1c2ec4101a0c8a9cd1c2e9c14a20a4710d1c799c5cd93ea38b12878942edd36a38b48832443f9d3aa391518247c43fa165e9151c928c43fa085f04af8a28a49470a1f058f8a28e7e4616cf0f8f89c8a7e4721fd0eaf8273c4e47179919524ec8e10021fd114914cc8e15160a7b04bd85cac2d56088706038b4f252471d811e1e87db4198215b09711c20a415161dfd05fe8897254470829062185e0c17fa15a905f585fac3fd6172b045582aac3df617fb065d85dec3ea63fe10b11859b43c260a63048e4d70e18863ec3053188b0c123a38bd0bf54fb0e188616c30f0982dec3de608ab05c3828aa45870c4305318318c7b060a2b055d85aac2f0d30c384bc835024187080104148310c1516178304218340c1606161d04258564c3ea617fb0ffd85cac11560beb0bed87cec2b0e15a90bb6833b42faa09230f6085e342aba1dca9221c7db42dd21d5d0bc64c10e2cea1fb50ff24fe0e10021d81049882d44128a1f6d0fda857042dd13d83841482ff42cda15a9050c8247253070c430ef187f8c2d861d7b05bd85dec2e5608ab0555829ec2ff60cbb05438920e15161f530ac98212c1a0617830b3687e0c2c5a091c9d81c20043fa23c3d0ec087d842b612d038ed6824726a071f8706238211c148e166705b387e143eea15c49b01c759c4c07084719fe4e80e3d96084a9501c29ec12f6172b0b558301c7b7934038444856f248070887064382a1c2e5608ab055585fec1976177b0fa9825b4747933fd8b3387b5c695a1f8496fec318c145535fd8ea485d24192a1fe50fda85ba243fb1e790f5a85814507a1ec4937ec200410520c43054582fac3c361fdb045d875ec110e3fbd0fa987fec1156161b0bed87cec6cfa084b0efe85e0c10860aed0581824b4124615a90bea85ba43aba2e7d8ae085e326cfb080104148310c1a061f830bc187c742c5a0bfd0531856a4156a1e190f5085b327f7b0c4305458588c2b2616c304258298c1a061f1c9edec78ec11761d7b0ed68e8f2737b080106218778c3fc616c30ebd823ec2e5609ab04b587aac3d6209b10ba08d2f612c21d80925ec340c2f0538bd8455832ea517b08290545894f41a060b030ad482fac1836172b04d585fec3d0e2d3d8fa98564c1095253d8bc182db43cda1f530b8e8f8f653ba17fa971ec2f541509363d8ad4898f6156a0a2a9d1ecc0f418852a3d853185b0a647b1f21058e488f618721e049e1ec200410521fd104188c872707b0a630b664a0f658e21d66981ec2c743ea60a630b1185b0a6fbb1e050ad9822e277bb0829042187da4139123dd841482a2c17d608871c76856a273bb09b506064a7762e5608ba98eecd6342f9121dd8426856b27dbb0b250bf24bb76157a215c9b6ec5d1c122d26dd9e36832aa75bb0abd180e8210c13fa285d0fc14b3762b2a27ec9a6ec33c414c924dd860b8e37640220d40946ec2af4673930dd922e8837616561eab0b95826ac2ff608fb1e764ad76179a0d4099aec3004182e161704238791c3f0e0d2705e3890841a81215d841482a2c603a08430fc1827f416060d03112ec56a410960c1b04d587a1a48bb2e8d04004e17619ca1724942ec20a415160beb04438be766fda15a89bcec20043cc217610ec04ae7675220d4099cec20a415160b2b065585cac15560a7b0ff582a1c603a08430fc18da765fda15a8934ec26643b321568954ec30042f921fc904308b132593b15a9057882722493b1f8905e6878f2513b0a4705134c27610020abd04e487b243de21f090ec04ec762f0a1e05198ec799c148e0ba69e8ec7b5c3e152d1d8f648d476155609ea928ec5e9c2c09391d84be85e647f823f6c908ec213414fa15ac970ec30043c0a16050f1c875e41a81321d8ad4859443b013c1d860087c442c220d40920ec5dac13560a0704694c076157a15fd04214ffb63ca21d8097f6c27f46fdb1703042549fb644220801062182cac3af608d3040382aac19360bf90efc85d643eb21d810edc85b0a6ddb0a7b04bd85cac2d561d7b06038f3b66b5a08d29676c2af4108534ed8ad4823c4139138ed8bfe8212a51db0c290acc82e642ad13f6d86008d3047b420d4093b6c7fd419153b6d841485fec3ff6172b045582fac2c36246d0ad487d442dd1316d860085f0418422e6d842287bd42f09266d851c8781274db1d590f024a9b62d86326d842585dec78db0aab05434b1b6125a176c9a36c77f41085246d841483264153215a89836c56a440db221105f54feb616d20ba497d6c34144f6137ad99568201a4f5b1775045587b6a575b30c90b6d4ceb62f0623ad8581856a27b5b15bd04214b6b61a0a0c849ad6c310c17c62a4c9cd6c7814140a16250fbc486b62d863ead9c26875ea5d5b17fb0fa94dab614e617e49356c22ac3e753aad9e3a875ea555b238504bd4cab6155617069156c301c2d56097a9656c2aac3cf534ad8afa8322a495b0d250f024e2b615ea0c8a9456c5d1c16ae36c09056c20a4151615550eaa82d542eaa0a770f4782abc3d5e0b5f0baf8777c17be0b8b19268eb3413c63a2c9716c2ae46c9a15e49316c2d041a813a2d8600830a41a4a30910ece8f8443cae155718448211c3c8e0b8106138ab042e4e2a510be482974542215890b6f82ec4739a156892e6cc734184539cd852882744531931cd8b458e9e41916088b065982dcc3e953acd86928f122559b17c91966c309c124e08470ba385f5c17ae2fe49c66c23ec13561eaa9866c58ac12a520cd8f23820dc74f12f4d852182d1c669a174705ab8308a669b168b0fc38591c482a08470f2382dcc3dae08370fa5832cc19152e4d9f28855a26c9b1d5b055587e6c5121))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x156891c3ca3b463193d879476898425b0f0c01069385c9c108e1e470ed38591c4be53e87862185a4c6c360cd29343c91b43f053a878f498dfea550f08ab06434ca1e2e4a0ba49143c5fec180e172b0b5582fac12f6246d04214c21e2e56285c9043cec1c3f06084305fe877f4720d3b078621829ec12f6172b0b55875ec180e3c070b614e41e10520c4305458a1742e5617fb1e0385b0c2ef60aab0ff582a1c5f393c078ff187a4c2ea534078efe8564c108622ad0ba94c01e101a28ed05858bfee4b260d269bfdc7f8c19a527fb86218340c14561e630f8e48fee73f60bbd18054b7ee16ea35fb9036891b24bf70a49048a4e7ee51f60bbd120d4c7ee2e5616ea90fdccc8c7df71f83042182c0c5c4526fb862182dd448da1f53046987fac2c460aab0bbd85b0a71f709d10ab44a3ee18020c29052185a2c11fa0cfd0ba582bdc3c9e0a6f04ef824fc10fe1fa905258cf6c3b4e0ba70bd387e9c5536084705238791c1a8e0a930fc38319c3ace08c70f338265c3bae0d4105a085b44147217b105d8856741132080d067a827d42f321d85051785c144476385b17ed8288c72b61da3062e87cf43c4216bf0fb88b4ec10020c430fa985d4c2aea1de30b61875ec11f6172b04d585bac3d5616c904e482c843b012d3b84008310c2ff608070b9582aac16561d7b051d876042d861d610ef1833341159223b852187e4c3dda2f9b0f10855e43b8a1f63044587b7416152fdb85a985a0c70b6165d0fde8e56a67b70c010521878142c0a226b1dd4828e419720b790b7182b8c163e0d4104af85f14166a0c4705238209c2f2e1d9d1bad877443b7e339b0fa985fec2e563b6a9badc2ec42f321e490b9e4ad6e180215c705e38211c3c8e1f870bd3897ca72b70c01052187b0c2c7226810f02835042f4e1fa7154d85b443c8e0d470ad182f1c3bae35a29c2dc2d4c174e2a9b05238335c18a52f9b85218eea418461e0516388795a67370c43054987a4c55361e050b02889ac77520cb905bc82c7c10c6095f0be282cd451d52a9b86008769c174e17a704238291c3c8e1f870f3382f1c1a8216d1051c8edca6e370a8b128d85cac3af6088704258340c4c3622ad0bc14946e3df617fb04698a60c3c2616bf04318d3ca6c371e230ee54986e18860a930f4985b0c10c634f304698778c2d7d241b8600830a41486168b05a985a0c72d60d410fc38311c108e0a470ae38769c182e16970f6b85e5c2cae1e050b028eea415c616e3120a8222c3e1617a90aa58203417621fb10ee888dac55b128eb8b6182dec2ef608ab055585e6c3d36336a9db5c5a6c1736336b84828251246d71683062e87ab415060cdd0b1e4e5ae1852168b0b68828e43c0a0ba71a358291c3eaa0ad50f338761244d71e050b02855e47751346b86008769c2f4e08470f2387e1c1a4e0bc712854deae2c8e0b470f2385d1c695533ab8623858f4148e179696d5c5a44187d35ab8600820442d220d11056f85afc137e17771b55c35044d571f870b2382d1c108e1e470ba387b5c6957083705ab8e2ae1486168b120a8e9e42ee61d7306458308c19661f4a9595c20041802082906148310c1486168b19918210c41861f3d04438321c150e16870f4385cac11560aab0b55826ac12d616eb050d8346c2cb60bdb0b9d826ec3b7617fb0b03879ac2f36155b065587aec2ef6099b060d87d4c3cba3fe11ad6856a41526162305c98564c3ad216c304828218c2cc60c631d918fe0c12420a010690858c4114217d911b98556415aa0c510600830a47d46165519b98ca2c128215710eb885dc414d2090f0fa782c3c6716084706138769c179216050f0287fdc3cf20c39176e8323c3e1e0b3318218325469b9338b852185a2c172e1e570beb824f418463a790eb9858e43e961e05065987e9c19160d470eeb4ca2e18020a43188583434161a0c3f059f87bbc3d5a0c170b0b8245c108e1e470ba38349c178e08671476878142b0a0bb09285c350451da16d105d84c42e1802300b1cf985afc13de3ba90f0289a043b4e17a706a08211c3c8e16d1069382f1c5fc5300b86008290c2d161dd305e987fbc3e161ed70eeb8211c1a8e1f870fd3897ce4cda0d409cf9c3004148634f305828319c14ce36f384238791c3b4e16470aab8781479e70d41069c8308a69e70c011dd4878144d023d0105d383504148e16d10f338edce188a09f505d84cdce52e6082891b9c20a42afe37e31f51859546f6629739b518bb742f1a1f6d05b483324192a2fb3060085a441a2217af056f830fc2d7e09bf0bbb8597c1a8208f3120a4bece2d22084e9bd9c29fc16fe177f0fbf8b4cc7fa60c0106148290c44660a410fc887adc17ee17770adb892cc2e6e179913008571c7a0208470b1c8d2ce3cae0c229259c20a45dba178d0fb682da419920c950f4a87edc176e1eb50f3c856cc6c0616c49699c30041486168b05a983434161a1f0d061f87ab4182e084705cb82b5c619a163c9119c2d4c7aa6172f0ea987c7c2ede3ba9056b8b1c43c093fd38600830a42d160b530ab8875c42ee2090f0f3f875fc3ffe17ff05ff877fc2bfe09ff0f7f85bfc49a61ff70bcc87f24184e084705cb82b5c619a093c9269c20a45dba178d0fb682da41992167f0f4a823fc3e1e0cff061c82bfc12fd3d5386008290c42a61e5904ac826bc3cde399290a9c20a463262edd0bc687db414a20b690664832543d2a3793118982b7c2d7e165f04cf879e42b66260311684de4e17de0aef0fb7823bc11e615b30f3c87c2c45a22593842387b5a73271e05163888b4263272293056f85afc137e09ef0fe78eea42f322de10f0248a4e1802168b05a98e44c462616d106a087e1c188e084705238769c2dae1e0504a98792c77512313852185a2c7c261dd31dd48ec7272270bef057782b3c3fde27229f09c30042d160b5319fe8211c3f0e0d27056b8350412a60a390f258252c2a963d0117f14804e3cce3fe385238275a5fc728ed05d84df8e7d4616551d718da8c5dba178d0fb6829441802169106888213c2f5e0c3f0bbb827bc123e) (ReplayFast.packedGroup 6 0x15a904b6831b43ad208010600830a46d3e0a1f058f855a451da23fb06248248417021d8115cf8211c184e1da70be4878142c0a16cf0eac875e411e20bc11afe8207a573f0a4306338795c2fae36cf0b828308c74f21e350ed9858e41916201305c24da7e1486168b05a98a0bc2c721e050ed387e9c10ce084706a385d1c3ace0ad70beb8775c122e33cf148f8252c12a6371b05e6825e43d5a1dc505d18e2b2523f3a790645832cc619d3e1f86118b87e74f2348e9b0fc32d46a49261f84148310c15162a2304818340c5c463def0b9582fac2d360b9b0443856a4120a20c3042585f541a8a372f0b3185b0a7bdf0c43054585fec3ea616230ac985b0c10961663064385a1c115616ab0bcd832ec1336286f04828d3be2c3a0d449277c75ec16f6177b0b95822ac155617fb048d820ec19761feb05438d5bc3ea53d6f849885b341639356f84008310c1516159304258340c6cfa17831ec18298c4f9d3a6f85218571c178e08470f238795c2fae15d712e64e1be2da20d409437cacac5a8d306f841482a2c2f062a230fc18a43c2cda0c19048e8d70c19762a8704254d6be14ba391c92d7cde3c631939af9bc782ec2535f0a7b1e978210a435f0c0105218d5042b5a09ad0611829342f9a0d409157c55e42ee61dcd0b02858f4715f1da71457c211c172d30af8fc9858e43c0a331d05c24dcbe188616230f118acbe3ea61dcb17fb87fea7a5f0c430545877ec2ff61f530b118bb3a625f17730611484be3b9a0c229f17c290c2d160c170f0b8211c1a8e1e570beb8775c1846342f8fa58e9e42ae6088a9417c290c18462f9b19478795a5f9f171d048e89f3e154216cc9de7c211c2fad2bcf9d818e6f2679f0c290b458235415aa378f11fd825e42c0a283d0b624873e3fc61de30b614bb3e3d9617929b67c30042d161f8705cb85f5c1a821f4b05e6831243ae60b3c9c67cad743d5928cf86818993a619f0a430b458210c3e7a394f0611858e43c0a334f8ed387e9c108e0d470beb8775c409d394f8b458795c2aae08470f2387b5c106e204e9327c7e0c10860b0311ee4c93e1802088b120a8775c1a8e1fa70f028581414722b549027ce9e43e961d7304454de3e178e2b0f15ad8791c2ef2251c91c7c290c1a4e172716c38211c3c8e1da70aab878142c0a163910884da3e15661f4a9347c77445fc53a8f86938b61c651f084704bc8b9c2791f0c8b1647c7acc1845348f8bb98222a491f08d30bfd85cac2d360b9b0fed878ec117609050ed68dbda561f0a430ae382f1c108e1e470f2b85e9c721f379706114a43e18860a8b0fa98a88c2c46166d0b618e8f418c60cbb055d822ac2d560c870bc3898f41095280f854585e0c3bfa367d04254bfde115615869bfbc211c1a8e17d70eeb8bf9267ef17d50ee548fde10020c430b7482bb416ba1f23173e4a7de16a616830ae385a5c5def165d04384dbde1002375706214ebde1066170a957bc7e0c1a060b031f334f3de51da0bb105de8d31c622e335714a38a75c4eee172b0bfd8e5da4eef080106148310c17d6169b05cd87f6c3c7608bb1a6b4e5de676e36b7061482a2c10960d031a8b85e0c2e561fbb0efd8dedc2f8a091f0f98859542ad21d690ffe82af43f9e2c491e2b4dede188608d30fa98588c2f2533b786148321c2d0e1e87045585aac13560cbb059d8306c3b5a32e715d04dade2caa08010600820a418520c43161b855a43ad216350601856a42fd61feb040d822ac155616ab065d832ac16761dad058e8b51c2f8a091f05988c8dc2ea616930b618218c159a3ba91340898b43b013237862188f1c14c63410961bc310c1a621f31048f85f143ea608d3054985a4c13c616c304318eea45f3624ad0aa687acc174e1fa3052385d5a53af080106148310c16f6177b045582aac2f36083b065d87fac3d360d3b1a6bcae84120a1dad0eb4855a43e62091f0be28dd5e1a8a0b1d0ab1826842d9933578414830a417d20a290581855a42c6a269716cb82af43f9e1e5516248d45c2e561dfb0bfd8f15a44af2a2706134f15e188630570bc98288c2c46279704694c15e2ea61f5304f189e5c6f2f16390f0249e5e148617c5048f82cc444d6308916204b65e552e35978fdd829ec6d2d39978ffd8301c115616ab043d825ec6d2f1ffd0bc149a5e452e17fb154bc5cac6a2d32978f5087862452f0a8b06018a51c2f061ecb0ba987d4c13c617c5048f859541662226b11e382e9c2c721f9305238799c188935178f1d822ec3b5a171c948bcd2c42f253117841482a2c15e626c7068182c0c7cce241715f38a51c108609fd0afe88972482f0a8b0ebd85dec2e560aab053d87fac150e08431c768ae8257cf0c2905458939c1096294704438321c2d0e08430b95822ac2d561fbb065d82cec3ffa1dad1973c75a42ad21f31048f85f145a8d24e794738a51c108528e784148310c151617fd0f65856a42fd6081b045585aac19760b3b0ed68a59c163a0a630ba94a59e188616c305118999a7ccf17fb11438d99e2e5623dc9333ca99c2f8a1f529533c200410520c2905458247c3e620b310ab4875a42c6a0c030ad48eb1c17d617eb0ff587f3c2e5608ab055587eac2dd6165b05ed829ec19f60aeb0f8d8556c1a0e0cab062d8210c14e60acb0ae588f1c11a60825063a855d42caa32270b848b49c3b020a7904c487794164a16f10aec829925a4f08010590832241392165f0fb887ad43cf208f30ef482c54114e2a27842385b9a644f08010b6487b243ee21f410ef487784171a0ca70b9082a8c148e1fe50eac82e9c2cbe1e790ffc48f1e180209e30b2a8be6c44d6177305d389054148e0d410653878243bd126c794a387e0a758f1e55040487f243bd20a2705238329a698f0b75123682fac2fd61feb040d85cac11560aab0b5585fec1976177b059d876b45a8f3a3d04694d51e7fc20c0b0aba8234a528f0c29053d825ec2e5616ab05f5878ec11760c070ed685c7416062ba10eb4855a43e62091f0be28f6f411a53f8786818212a5f0f0b030fc14de1e18521dd104e8876fc3dbe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa430ed38f7fc108e17731a595034615c60c22bfa8c5d442d095f5185218349c2e4e1f2704238791c2e8e1ed70aab830dc7c3d4b51844487f943c320ca1053c50d46188616c30f09875ec2e561efabaa8c59546f555551a12085e0c10860903068182c0c3e7a654112778ff84e4a1415186148795c12ae155704238291c3c8e15c7055385c9c78fe1569062487c62e4a30d252128549468c220a42b128c78ac3e9542518b2a95144b8a32fb316d58d6ace8a316910bd755146f0a21e6f05b79b242f0a30a430b459de442f860bd30be982fdc3e9e300b04df895fce322261ebbc8c30a42d166c910fbe833f43dee154f0f3782cfc3f520bef0b5f88e3c6f1e393f38c89ba442ee61dcd1157858f415621f970f238271ae3230c0105d082f343b4216051c57878f2dd230c011dd48be6c3c0a268105d383504148e094d0ecb97242e5230a3d044587c2c2bea15a30622572463d6615dcb648c30041486168b2588879642ab20d2f04d7968043c0a1d730ed382e9c3f4e084705238351c2fae1e670eeb87d2c74f21e35064582f2c17094b1186148310c2d164c110faa82b542cee098f046f82bbc15be238f1bc78e4fc2fa25e11043185b0c2c461e230fa989634ff415e1186008290c84220ba105e6858148c231da704338211c2e8e1e57048b8308c2c9a1eaca108c300477525ce113408e1ba98230c0106148290c2d1646a124f083434161a1f0d0ebb85e3c187e084105e187ab4182e1617048b8211c3c8e174706938269c172e17d705e382f9c10ce28ed0b1e8e9e42c0a08f30eb987de43e961e35060682b143b6a227ea4f0c300418520a433c7087e4410a20c51130f856dc6dfe26010406827d4a9c25ce10b1c8308c3cae394f042390b8615661ed70645573863c0a331d0ec2533867bfe37971aff5538614861ec30bb98d7faf1c30c0106149d5843ae217710fc082ea4109e5b610bb988abc127a0b0f0fcb8987c3c8e09c7055856d861486338b04238769c3dae1e050b1c8308c729e0d2b26b0c2acc1915756185a985a0c471e378f3b308987c727e091f14768906c3f6209790b2e85814dcc309970f2385e9aecc30c01062185a2c2fa27ea139d082e0414721e050ed387e9c108e0d470beb8775c74f20c8b04199fe842e5617fb0fa98588c2d86086317cd832cc80c31d730fa55fe8610520a8b05f58786c3fb608bb044389bf42b52084b1ab7823a4565d73a18414830a49b421f530bfd85cac17d649a0a6d0c20a418520a8b0ac98212c3d0e09ab060d926862b521d690ab4830041a6236aabf50c30047bfe24150f028581414720ba106a051a8618020c43052187bbc3d6e090f04f789aace78217d125908f7fc3c0a1605065c82e841a820d393f9085cac2ff61f530b1185b0c10c65a40bf90c290c1516169b05cd8221c120a084b06a28232c2ede394f15c852c8610020c0104148290c1516168b0bd9823cc2ee61d7304779a8842e560b2b05f58221c4dfa15a9042582d4411961d810fa58e53c124217d7061183504108e0d390ed387812d4430c0104148310c15160a1b0bfd87d4c2c4615930b618212c14c61663064382a1c2d0e1e871201822ac155616ab04d585eac2f36155b06558266c183609050ad4835149182176f25e0c2cc41a8173c18600820a418860a8b130f9b5042ede17b3047985dcc3ae608ef27a085cac143617fb0fa98588c2b2616c304258298c2cc60c87054387a1c11560aab04d585eac2ab60cbb06558306c50de15a90b0e825b43ad248c106a0825e42c0a1da704238319c160a22d0a460c200418020b8105a08e44c3b020c891afe856829e830a8b0b458221c109620c3046589bf43e960a510beb830dc108e17470ae387c9c5fc56d419eff890543c0a7e410b025950610520b930fa985fec2e560beb0443856a441861f51137e5f90618020a4312778987c2ede157904bc835041a725a4186119a9063cae394f0423834ac3dae088aa120c310c15161dfd1ddf893bc7fc2678110fd8212c3d060887064387a1c7f7e172b0455826ac2ff60cbb060d87d4c2c462a3d1ec159e0610020c0104148310c3f960d030fc18a88c3e7a0be9055a8fefc2fa21e310bf4828c468fe172b059582fac3c36171b042d8256c3fb608bb04838221c3b0e1d811ab7828ac16821f530bd98318c100e0c070b61829e4155616ab0511827ac2bb673010f7787adc121e0d2f0ff7827bc17de0aef0bb78fa8c2caa1691120a8f7fc50216f01861b85d1c3e4d77018b458349c3e4e08470ba387b5c186e368f06855cc067d4665010b308da8c3ce60c950af285dd419920aa505925940618020c29052196804d8020d0d0586875dc2f1e08df061f82cfc3d5a0c170b0b8211c3c8e0d2705e3889fab4030c0105218796412b209af0f3782dbc180a16551eff5b00618020c29052185a0c6bfe20ff0eb885dc418d20a690fa782c3c2caa3dff0b02855e418460957052385e5c2cae23ff8541824f27bff1da71bfb87e9a6bff0c0106148314417ee15b70b2a8cbfc4c0236ff85e38ac3c3c8e1579128e4cbfe1486080d067a8222c3dae08470eb38795c572216c4907fc59544afe3b7f1d3f8cf3c143d3b7f861485a2c11fa0cfd058f85afc455e282e92bfc290c2d161dd3180587c7c3e1609790eeb8da042c093a7f861488e3c6f1e227f8ab48f1fe51da09d105d84d1fe18861efb0bfd87d4c2c46166d1ae14fefe521e253d0bfd85cac4df93bbf854582e4c3ea617fb157b85cac3d06088715118212c156a0801062182e4c3ea617fb0ffd8201c2e5608ab055582cac17d61e1b0b4d87f6c11761d870ecd857ec6cfa0a2b0f18828c418c60d050ec08fb0c2ea20d230b424e4fe10020829062182a2c43f61f3d19ef85cac16560beb04438212c3bfa1783106182c0c4dfa15a9047482d446e5e1d810b618248410c6395b17cd4cf7e10520c430545856ac14361efb0bfd87d4c152616230ac985b0c1096086305318598c18c60c87054387a1c60de08ab0555826ac12060b030f418556c19760cab060d8987c50de) (ReplayFast.packedGroup 6 0xc870b95822ac2ff6155b06838f50414e6092f040a820d4187217090fb282b9c148e0c91051382f2292330b530b418234c2ff608070b9582aac3c360b9b0ec385eec51220a2b0ade82cbc11ca0c2d0b12878642fa20c910bcc87f242c4e1e4705e38265c2cba1fb0a20cc2a2c115e084904799afa49fd2172b04838221c3b0e1e7337f4c28ac10954fe98fb58596c16b616070af885e5416660c64b5f4c57e42d2a16610f97858242b660bc92ef4c309c124e08470ba385f5c17ae3a790b855e7a62f321fc8acf4c20a415166e690f458564c3bfa0cd30bc185fec3ff60c07058185cac115616ab067582fac1736095b066d8241c2c361e5b0bed87cec3c0e15870aed856a42faa1dcb0bba89ec4125e1e252cb4829cc2caa6b690f5e822f4151208b30bf282e942d6a0b6906a296da62c3a0cecb5b4c20a4175e23f7064982da46b560ba511c787cbc116628ed061c8bb743c0a2de10467565a62d7a09bd065e85bcc2f1a0a890bf285db469de16b4b734c2a2c9b5216bd04de832f440da5a3104148340ce462178305fe856a415160b030bc19a8c410960ab5046985fec3ff60c070b95822ac2d560ceb05f58786c3fb608bb0ec3823ac3b361e5b046d8576c3d121e190b66828ac2be217751ec1824742de61e6d043285a143fa94da984149e8c41a0608d30bc185fec3ff60807060387bf417fa172b045582aac2d560beb04ad8241c3b0e08eb0ecd8796c11b61e070bdd8576c2b520b33055a85dd4145670a90f5e879cc2be215e5043285fa43faa253d05c985a12e1531e731a0185792c1530b330b9982d7413aa0ba4b794c200410520c431cc68e844b89208d30bfd87fec100e0c070b95822ac155616ab05f58786c11761d870b0d82c6c11b617db0f9d82bec2b0e0c9b0bdd8576cb39240290b61990a42b520bfd0bc18340cf46215930bea8772cade21d810edc877e413f2245d05b0856f447ee09330fa8820e2c8530c43058185e0c3bfa7a31055a938c4145609631346500a6100208290f499f7242b520b030bc1877f43dfa7a31055a85dd49c6273d10ec082b64986215bcbee4c310c17fa178306819e8c4fba217d526188228c3b9559c98b5e832f4c5921e93276482ff42f060d033d18830cc67ed4ec98400820a42b520b030bc1877f4f4620ab52718828ace0e21d80b164c310c2d86082906218234c2ff61ffb04038301c2e5608ab055585aac17d60cdb045d85bec3b0e17db0f9d8561c193617070aed985244d1a15b904b18558c3d7217f32aa4856a4160617830f8e877f418320a2b3d185552610520a8b051482ff42f060d033d1885ad42d961774b0a4c200410520a010edc82b342f1a1d630efc85bcc3f660d213d1887c742b261dfd058182bb43b9608e90ad4571261002082906219ebc4f46215930efe8334c2f0617fb0ffd8201c180e0b030b95822ac155616ab05d582fac2e36169b05cd8216c19b608bb0ebd85bec120e08870b0d82c6c3cb617db0f9d8781c2b0e086b04f585d6c147617bb0aed856a42faa1dcb2b7887604ac1208753d848590c159a4a890b798758c2f721fb90b5a52a26ae121fb90eb1827942dca4f092c44822f42aba23f70bb6855442c3a17e10ad056226116615bd3f8482bb419da0d2d0b0e85682fe1308290fa882da456714f09976e9e0c4116557098b3985ad42f721d62bd84c200410520c430b61878cc186616330f9182c9414e60aed0bb687d4416d20c1d0b0e82414fc121f2d0ade83324191216a106a285ad2fc130801059085c841a8a17e50b5a5582610020c430bba877ccbfe216c30539878cc2c661f23059282bb42eda1f51060e85874120a0b45280485e542b7a1f2d059085c841029500984648325416927ff1863c85682bfe30c430b2182b3493e20aed0bb6855442c3a6df10eb1859cc192a1f150472822cc2b4208bd0bf05b7c610021fb90b9087cb4b3e22edd049985e52b3e308b30f4a856f293e308010aae822cc3e2a15a50b3985ba43ac60a6d065082c72ade30b51057685a3447ed7af18400820a418860a8b0f458340c52a208d30bc185fec3ff60807060387bf417fa172b045582aac2d560beb0f0d85c6c2d36085b0fed822ec120e1d870ed582c6c3b361e5b046d87cec15f61e0704f585d6c147617bb0aed856a4156a0a2b27188760492e21e930b3685b0c3cc6091ca4b8c20a4188670713fd887af4a4e21643063989fec3cc60b330b92878c42fd2091d0682879b410da50b0a938c310c2d861e730b6687634192a08890f8e85dd43c626931053c857642bca16a505515c1c618861fb30b6187634a2617fb1840090ec4118216c10ee0823b42b7a0c430f9687d34143a16c30f398786411ca7330a1d8c200418867ab10bba93ac42c860c7313fd8798c166617250f18824742b7a0d05043687cb4fea21f413758c21943fa94eb1862185b0c3b1a15bd3998879caf5630c430b3a9f2c42d861d8d055187ccc3e2a1e72be58c20041886164306398798c166617250bca824742b7a0c65043687d043e5950b1840095cc4118209c10664859d43d2a1e8505ec55cc6fea25b310fa48232417815b318bba87f542de20864b998c20a42eea69310aec82a8c3b4a16a52298878c42fd20a790af2514c63e3a28bd0f1682f02d2631f330fea827641545513184f985bcc2eea0aa30aec827643fa94e318400828c4652e1f1cb318c7e0c1a063efabd18c2a2cb463084b3518c234c4b1a0886b918c340c3e6a08730469828ac2ff6172b0ec3530c610020bf904fc85c8415c21d80bc18c200410520a8b068182c0c3d06084b0ad48575419e217751db685ba416a21d810bec82b343f720ba50b728758ae7a3245d05fc8b37419b21fd4bee8c20a418861dfd0bc182c0c2b5217d50ee5858cc114615bd24e8c917417f171d184f18a60caaa224ef1ad65fb4618020c290ab8875c417921ff6ab68c212c110e0a870b9582aac3b76177b1ff0856f2a5a30a4306138789c108e0d470f2b87e9c184654d18abc85812c9a31e790b025134610021735064a92d42d1a3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f530b3082e4c3d2616550bec8783c2d860b3313558789418c608650bf285c3c840a088ea732c2004188666310f9e96ce413c671d10fcc8216418b20a590b2c832dc141e16af0ad7829bc2ade09010f808350c3e865025176e826f43d7a40650b2a94e9280cb0a8b043a85654192a1e130f7d85cac120e08870ec3879ccd04a1dfd0f419bfa2a74b08293652877f417fa1e833952975142b520ab530d285cac3c36095b0fed822ec120e1d873b82586961136165b0fad85b6c3df617fb0b0385dd43c261f53059987be41726174937585ca961516084b044385cac3df608f90f095b29610520c290bc18340c160656250b958226c2cb61efb0bfd8581c3c2649850f7c8321c3d0e17490ea4822ac1356155b06838306c14e615a90bf2875a4115e08f30fa982e4c2b26092f30548249410ca1f2f0ad9820d43e1630070f6b8575c108e1e47069385f5c17ce15691d3c8e772ac4b0829054582fac110e15a904258564c2faa7c253112c22ac3ff61f52be12c20a43cb617db0f9d8781c2b0e178d0ee582bb47f5a08b2b412c57ec15567025840392612a04b082905458233cb08a16bd065e87bcc2be60bf305d7829543d2260c50bc18340c160659c50b9582fac110e15a904258564c2faa1dcb0ac3822ac3ff64984ace2c20a43ed60a1b0b2d85b6c2ff64985064387a1c115609ab057585e6c2ab60adb060d82a242b5217e5346287ed42d6a17a506a2877c43ea617d10b7482e4c14a2092f069285e64735d68c58bba9b11413aa16090f975831610521dfd05fe87a0c928a5d450ad482ad414561d870b9587dac2cb61f5b0b6d85fec2be217753e8287d4aba8b0beb0bf585cac115617fb041d832ec3ea616cd0b3682472928b0a8b04258b88c110e0c870b95822ac3ed6165b0bcd8556c2be208650f9785824d88a08b50b9a82cbc115e162533dc85e6458916c45944887794165e08af042499ee45d020bc8ac22c79548f09684585ee8322c7fc61d96a822c5a2c3f0e164704238791c3dae08373bc2c7d2c74f24d60b3c2c7dcc5e9947859355906142c26095d0ade876ec2f76172b055582fac3c361fdb045d8221c100e16cd24c287a0c501e3d830fa9526161516178306818b4f2c30b284d05e450616151647b9294287bf4117a17830f098340c3df615fb0b9582aac110e0807169e54a1615166cf9237c9b4143d160d030bc182ff4f10a1f35065a921e2f10b08290bba9ec142e560beb0f0d8256c3fb608bb04838761c2b5277059b3e828ac2fd215e50f395ec163ed6165b0fad85fec2c0e15f10fa982cccfa0b086505c987f52da0b5c050fda914142f060b033edc5141615161dfd05fe8212c110e0c870b95822ac3ed6165b0b0385e6c2ab60d070af882ccc51220a73043282cbc3bca1f2f0b12822bc840b2e1d3e02c23cc7bfd5c05854585dd4c7f2084b04438321c2e5608ab0b2d8581c15d6155b068382ccc14e617a50f9799fe45c461735045a921e2cff31783058182a242fca08af0479834947bfe2e1cb1fcc564c3bfa178305819a7e4709a0ceb04ad8336c120e0a891b5685ad2d3f31f530bfd87fec100e172b045582aac17361f3b0bdd835142b7a161d163651be62db609db0aed85cac155616ab045d8221c2f760c071241856f2d9f308750b3a9f1e43bfa0bfd0f41915e4a1f21f2f0f8a9a9649fd150f98b04856ccf6f20b93049787894106a0c390f0287d948ef3573905d35ede63ea617fb0ffd85cac11560b9b0ec38766c51220a2b054285ecc125e3ea31eff888f28af30a8b04258221c190e172b045593fa42f36155b068387c5451220a730f9782cbc102a16090b1285c2417921e2729688351c12721fa70f025f1e615161783068182c0c80f2084b0643822ac2f3649991448921e6115e0b2f283cc23cc7bfe67b8a03cc564cd77208af04798f7fccf72344d059759ee62c4a64d0a3dcc30042e220a1106a05aee693321f1504558781c2b0e08b30ee55f6e610520a8b28dc822bc933208ab0bf58321c2b52084b0ac985f54e37367390bba546e610520a8b04798f7fc8972084b04438321c3d0e172b0455826ac2db6179b060d85dd4512215a904ea87754165e3ea30f97824bc3cf20c390402512e62b2667390bba85b542baa0bd50f97824bc2c1215b3061c87c2c3eca773984eb95ce6148e0ae6b39cc576c8e7316ab060387d4ab673080106218a544551a206d209c9bca43f320859062c829642cb20cb7050785abc2b5e0a6f0ab7824043e020d430fa1967a28273080104148310c15161715043a859d4c5b2398d1d089712411a61d95044a856542d2a17fb0ffd8201c2e5608ab05558786c117616fb04838221c3b0e161b0bed87cec3c0e1587051d85eec83b2084b0ac9877f42f061dcb0581859cc2b5256f10ec0957642df21db904d085b0c2c661f231ca0856f2abb30c4334ec858cc2d860acd0eb15a766188608b30ade8228c16c215f8a0ecc200410520d03051585e0c3dfa0bfd0ad4938c43b0215bd0f3982b842d1a1f4d1ca058b6610020c430fcc8216418b20a590b2c832dc141e16af0ad7829bc2ade09010f808350c3e8655590b5e826f4152a099505d78233c115e1f2f0b0487a4410920bc906138789c108e0d470fc38795c3f4e3e113aacc34945c395559a3cc87af4192a1e9505d7822bc3e5e15b30649823cc3e161ed704eb8211c148e0d270573989641a0608d30bfd9a9662e5609070ec3879cc14556259861482a2c80b217830efe8b88c10960be90443855a42e560c35048485fec3eca3d41061c824ba80b30829061482c0c3d0615a90eb4855a414924e98a3ccc20a4151608cf344c828a417fa178306819fa64933208ab06438212c2b260cd30bfd85cac19d6095b04839866293330aeb0aad8341cc3330a89053982052fd3308af0424823cc9d332211054582e6c110e2891042582cbc2b261eb50f3c8334c162a1ffb0b7387b9c1156084705238561c3dae1fd70ee58e9e475ed68998414856a4160617830efe87bf4151644190f8a87cbc2c1215b3248c8212c110e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b056985b4c13a615d30efb8753c2e9e1d6f0bef87cfc10fe1ebf0b178be843b0208e90fa882da43caa09210fd285fbc11ba0b9f054885e64124a3d3104468db044d560d41059c8ec32b05b0c430545856f49f9a16d30f6985fca805b0801062185834121a176ca7e6c2004fb9a0828abe6c200410520c43067682bb4121a161d30e6832f42f1a1e433ee6d6ce418e20a710b38879c41a6e0c0f0b478763c3c9e0b4f0b80858a4ddea1f8eb0e6c2004188615bd04c6875742d860ad30efb8753c2e9e1d6f0bef87cfc10fe1ebf0b178be843b0216e9054885e643caa09210fda87754120a17ef05a2824945bc23d310b8f8db0444d540cd84149ed3415155f4d8400820a415161e01068095534d69a7b4d8aaa875542ee96b4d84148310c15165b390ad485b4c3da60b510bf982bb42b1a15bcaaa6c20041052167528a6856a416a216e90ae082bb2a29b080106218777c2d861d8d057685b0415461df33326c25742b79464d8400820a418860a8b05a185d0c10c6164336c6828043c025b390f2e855543aaa17550ac585dd4871a0c1d0b0e82d14cf1a1d6327c6821e43b2a16952bc653e3610020a952dc655e36971a15bcb3c6c200413e616732dc6c56f43e2a4b8d8ac685ccc15da0ac1046e50e361002176d0f60833b2db1b082905459fa34f46209550aaa8755413be0cdf0ae785dd42e2a1e910bcc882b2fd1b0801041482a2c2b1608cb2d9c831c414e216710f38834dc181e168f0ec78793c169e17010b1485fdc3f1e510d065c94c342cea1dcb0ef9856f42aba0933057685db42c3a6f0d067c87f62de1b7b0d0f5c85be41a0a09b1054282342f61b0be10bca826c417722fad046854c361486168b377a998342e1e08550f488324c729e0c23049c8cd3c1409590d8fec820e4f06a0bd50bba54436981a7a0d377a998343fb208390efc857843aa27c74b306c24cc2baa1fa4bd06c59d43b961df304d2856f43fb2155d044a85db42ce60c1d0eb153036d7ea08750b3a8772c3be615bd0aae82bb42eda0c1d0b0e8758c2e8a1673068282254150a0be104d882342cfeb08010414856442f220cecb5fac200410520a430638829c41a6e0c0f0b478763c3c9e0b4f0bfb87e3cadaa16550f488324c729e170f0611824e41a4a17991e92892b2ddeb0c43341a95ed49f6a15932a3a8aa3419a6398d120e85fec3ff60807060385cac11560aab0b5585c6c2d360b9b066d85bec120e0a6b0bed87cec2b0e086b0bdd85c1c2bb615bd30ba8590c2f1a0aed0bb6830742c3a6d750eb1827e42de60be10ee5826c417aa08d0b6bac310c151609630bf985b2c2eea783505f0826c411a227b10b2283412c2eb4b95061985fcc3b9609730fda82f542bca09052e3a829e417f216b10af0529d614861e570fab8308c3b9a1ee2be3ad6da43d615c7585a285874186208d10676551d6c0ea4b950bf1856f43b7617bb0b9582aac110e7024b03ac578c80eb1f530ade8201c155617baa7dac2a2cada27a30abdac2a2c9b6a0b930f498564cf462084b044382a1c2e560aab068d85dec6b5a17d8a6dac2a2c8e6a79b532dac212c709a0886bcdac310cd96a1643175687d4c2e561ffb040385bec11560aab058d85f6c3e7615870bdd85e342eda15bd060e8578c3ac616f30ee58575417aa0838b65ac310c972a0d2304518334c731a17fb0ffd8201c2e5608ab05558241c2b0e17bb0b838772c2b7a1fb50bf98579412e54735862199b54826a4b9506918228c19460cd3120e87fec11560a6b058d87cec2b0e0aed0bb68772c2c3a15d505ea823443bb20af904d8504d618860a8b0b218598c12c62ead0fa985cac3ff6080706038336c11560aab0b5582c6c2f7617070aed856f42fe616cb051985dd43fb278358adc87ae42d69683584de9c654197266d504658564cfbaa5b150fa987fec100e08ab055582c6c2fb61f3b0435827ac2f1a0cc9057682be4efc97dd58b459335413c636c106698795c2aae1ffb04238791c11561ed7041b8796c74f21f4b0eb995b542e1e0c550ad985c2aadab15d505d259b5618860a8b3d188212c2cc60887054385cac155617fb0bbd973562d8616230fa953356119615930b2a8310c4d56394f20aa8218c2c861663175687d4c2e561ffb040385a6c11560aab053585f6c3e76086b04f585e3419920aed0b309a5543bc21d510f07878942c0a1da71eff94944108e0a3d041e8ce2ad2ab1eb90b708341411a20bd513d85055618020c29052192e54144673952fa88f8bc18460cd30ee685dcc3ff60807045582aac15f609eb0664859843d5a088d0f2682a8c1a8208330f1987c2c2e1e1ed704eb8211c148e176705cb8db3c15ce0b3d0b1e855a42c920add2dcac30d4d72b08a505b252e56435a0c42b9cac310c14461e2304099a3443ea617fb2e4a85cac111e171b04ad8241c14f20a73059a82f92e32b0c4320728232c2b2651150b218288cb62a7f1504f18788c2caa26ab34688e13412b60907053985f94111e1f532e4ac7fec100e08ab05558796c2b0e09eb04328772c1992170f05ea859845c3a1e250f075fc56551a0cd304fc8201c1556086b04f5833242d621de0ad8ac310c1a4608a306518334c3ff60807045582aac14d60b1b0f9d8561c13d60aed0ee5833242baa0bd523f287762a22b0c43175685cac2d360b9b04ad875ec2df609070b619ef943ea61ffb0403822ac15560a6b058d85f6c3e761e070ac3821ac13d6178d066482bb42eda1661060e85874b9ca1d630b39857943f6a1dcb045999f94efcb1de10ea885f62cfcb0b5923f2c5b8411a17be585218218c3ea617fb0ffd8201c2e5608ab055585a6c1736095b0b7d8241c2fb61f3b0435827ac1936178d066482bb42eda1661060e85874b9ca09f90eb1877842f6616730ea88595419263dff0af282cd43c1e394f1f518e43ab9cb0c4304f18318c17c617e50ef08223c3aa216550479824147bfe0d4533dc8343a81cb0c4305459e8c4109609e304438321c150e172b045582aac2dd60d1b0b2d85fec2c0e155b0bbd833246b5a) (ReplayFast.packedGroup 6 0x63838419856cca3da15d50b875b60e1486168b2b419da0cc30608470beb8e9e43e961d731eff8c93c721d618385218769c3dae1e050f85858e4625d76839e208290aad07168b0f2b8555c108e1e470f6b820dc74f25f3d0fa558a0e14860c2723ae8211c3e260d131a595d20e2d160b530b4185ac42f320d2504688a7dc17aa084728f685f5c10663a790fa5875cc2e1641030aeb59c0e181e1eaf0b379a0f2b6076303060385aac12f63d61341e58c0e19a666ed1eb08a60aba070c43054585b4c2ba6178b0fc5877dc3a9e174f0eb787cfc3c860c9137fe9b80a82071e4705e38265c5ded6e03847c831f4cc060b513bfe5980e10020c01041487d4c2ff61ffb2bfe85cac11560b690fa882cac16361e5b0bf7834942fb21d81063285e6453ee092105cf8211c2b6608353b4e97ff63f0e0d40b7fec20a411d277fd8fa995ff6105217fb060385cac2d560beb04bd8ceb2e7fb0a8b2e9e9b9f415a6178b0fc5877dc3a9e174f0eb785f7c3e7e087f0f3e973f42daa0c910fa985fec180e172b0b5582fac12f6178305818be843baa09d50bcc85fbc173e09250ad99da7418723140be7ec9aac8f715cfdb37685e0c16060c91347e85a348dda0aecbc7ec26e42d7216b4b47ec200418020829061482d4c2d062ead0b9587d4c16560beb0ffd876042b5208ab0490875a42c3616e90fb885e641a4a2c490fe48309c2c4e08470f2387e1c1a4e0bc704cb835042ad2165d05c4821c479421fc10689932f2dcfb080104148310c151666ed23768f5842f060843067682bb41a060b030f9e822f45d5a0c1d0496834b42d1a172b0fa985c6c2d360b9b066d875ec2df60907044387fec100e0c070b61822ac155616ab0431829ac16361d9b0f2d8781c193615db379e831c414e21e710654834dc181e168f0ec78793c169e17010b148212c2f320c913c5e8349458924cbd0eac98af4adaa15d5043a87c54130a16730482971d410f21d62b15ec22cc2e1e51ed061c82f543c1d4cbd86008290c62821e0505c08a222f17b60bd05fc877e4b21a78350aea85dd2c17b16750b4a822cca3d95f3d8eb985c2ade7b082905459399412aa15550eaa82d542eaa0a770f4787abc2ebe09df05ef824a4aa795d3d9d4382a343ff626ad0576554f6cdda46ed0bc18210c19da0aed175685874125a172b0fa98dc3417360a07067782d1413560c1f0bb582894f8ea179906488eda2e47b0c01135591d747899423db88e833b2f87b2aad2732570f66022226ab61ec2004e07a15812a1ec7cdc101e0aaf0637825bcd07b66ed2732520f6544e0b14b81ed6bb413c64b1d25ee93f743caa0bceb7eec2954166d4fddb5ee99bb47ac21e550bfb82cdc2b9e71d0b5eec79542c5d4bdd862182a2ccb3a08c3056985b4c2ba6178b0fc5827dc3bee1d4f0ba7875bc2fbe1f3f043f8790c16861ebf0b179b9741426097d2b6e89aac783956dd84ae9f97411561f2b0bf58796c2fb61f3b2a6e8be84160666ed0bc1573762b66160923ae87f22e9bb17350bba5537610020c290eb494d7416a20aed0ee08570410ca0b9f0ad9858248eba1fc9040682664aebb0c8b17fd855a28ebb0c2704938211c2e8e17d705eb8cc92a6bb08010600820a43b02178d049082bb43ea20b69047485fbc3f4a0b9f0bcc820d42b6616093b4e9ac743f917e5d85dd859ec7b596e5d8f489e9743c26565d8afd82aac100e1f52bd2ed9bb42f060843058187cf4197a1f530400820a42ff61ffb0b95822ac17d6161b058d8796c2fb61f3b0ad49ae7416a20aed0ee08570410ca16e9069285e64173e1dd5162485fbc187224acb5cec20a42f1a0aed047487d44fe1217ef069282e7c2f320c391624892b2cb3b499d0af185f8c972a699da376900b2933b66ed1eb08210ca93a5c9d201687cec11560bbb33265da7618120b390fb287f24513a0ae6ad4ec305c3dae0c370f568e9e4147a088aa14ec791c178d7c9dab9682002b93b35ad0ebd85cac3b76664caa4ede274813a673920665e276188609430ba1900b43c261f3b0455827ea813b095d2a3a5fc7618020a43068682c343c3e0a5f0f5699ee4f63b09170ba38219ad63b38dd061352c7610021715370e858043c020d01288e9d4742fc65e1cba8ec310ccdda0843175685cac3af616c304ae981d2e23b26ad0ffd544761516178b0fc59ffb4bc3b095d3df65b87610020c43054582574c7da08ab0f9587cec16f667f5201699fb415a6178b0fc5877dc3a9e174f0eb785f7c3e7e087f0f2182d0c3d7e162f0ec0859f412426fed3ff6c2fcc450e1f52b7f6d6fb43cf60aab0afd9b7b2cfdb6bed0bf19efb6cdda5beda03a8210ad7db0c430b6199bb4c0ea0842b1f6c2eec2cf6084305f9856f2dbdb1e13135585a54112a3c1d05cf8557c180226ab3d76830241a8151ed854585fec3ff6172b04558221c2b0e1dcb042555bb6108666eda39c825ea8ddb62250f9d5ebb610926184ad76c200410520c4305458334c2ff61ffb04038301c140e172b045582aac2d5609ab059582eac19d60beb0b8d85a6c1736095b0b5d875ec2df609070443829ac11d6161b058d8766c3cb617db0f9d856ec15f61e070ac3821ac1936175b0bdd85c1c2bb6097b0bb58f5842f06084304818340c16061f3d33fa91934be9a402d379685c5410ea1675235682d542eaa0a77054787a3c3d5e175f0eef82f7c12520cdf0ae7876042d861e5d04908288cfb5a0cbd04c6829cc15da176d0b0e95eb411ba0aa30f52827c2af5b080106218228c1a660a850468826c42e42379d0590820542f297dad86008290c2b7a0a9504ca87e7c193e1e9104248582417920c270f138211c1a8e1f870f2b8785c1a823e110611879343b9a1eaca356c20041886095d0ade876543be60a9504ca8772cf4621d4f0f218be843b021df10b4485e342dd23b6d0bb685544120a0c1d0b0e85f84168a7ff0af96c753c5f416f2da06695f3414a2672cab96c34846479672d8400820a418860a8b2c16934b410964e650b61829c412e2098d0b19823729a5b08010600820a41886))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fd30b2a9e1cc3d7a1f532139c5fec180e22870b9585aac17fa0beb04bd8be1c5f417873841487afc8a660a2905fe92ccc14fa0c9327d95fece11e609b5052482c529f6751932b5191ccc9b661675064a87a542abe0b9f36198b8743c4a17ef0fa988a1c3e923b6ca6d9c20041802082936199fccc2e3e1f530bfd87fec100e172b045582aac16560ceb04ad8796c2fb61f3b04f59c2cca9661d810bc68248415da0d4105b4823a43ea21fa50bf7892b416720b9eaa59c200414020b5104788262415da0cc106645c2ce166a1de5065c834942c097f3386008290c2c4a1e050b02855e412f23cf2a399c795c729e0847069590b8296670abd05788c0743eba167b0455856eaba670c29057a856d4136a77010ab4594ce1a4e1568a299c7ef4b4664e330b8f5a4ce18020b11060883502a26708290ad4904ce709a0beabf19c7bf459d95e33844482f92dc671f250f0a538ce11f20c932a1989aac2abe6c33283c568ce3ea617fb0b9582fac3c361fdb045d8be84160654d2b619c300411221e1106a0550ceacba1e13066985fec2e560beb0f0d85c6c12b61fdb045d8be84160654d3226853f4e105209bd05ca87fcc160e17070b9582aac17d61e7b0fc18210c16060bfd0ad45774e10520a8b2ee1875f43bfa1efd05fe9474c15a6162f35ee92c4cb5a551d3ab699bb4c3caa5ed2bf69df64c3f055ed3a58992d4adda717f7059b8573cad8556d38afb82d3c17be173f341e56b4e96a609f70efb8753c2e9e1d6f0bef87cfc10fe1ebf0b3e9b14cb1a554d3845a878c49c6216cd0f8e5634e1852701304f18db0419a61e570aab85fec108e1e470b958309c2e4e0beb2ca98be843f920be91fd052d4ed4a6495321a9859f419bd4353b376859f4baa70b77041f87e3c9cc97553857b8793c127e4e64a2a9c7d4c7c7a091caca9c9a74185169539d7c8301a92a70af32f29825542ebe09df31298337abca77b1323299114c15ee1e4f049f9a0f28ca70c770b4787d7cd0796a53845b8303c3d5e1daf341e5894e88a60a770f479514cd8a73c1d05a38a2b4a325545386499c04ac8a715b3064f5114ec3265d932fc99414c1a6e1577341e5414ecdda7013063882e3c9cc95f9384f18334c2ff60807060385cac155616ab044385eec12f67d930ade87e0ac727083f0fc796ce2fb273f8705455764e1002082904c8876442f22093738098278c9cc60cd2b4c9c5a2c17ae0c371a175464ec1260a42b0c9d7a4cb9260a9105bb57a4e14860c71069b87e3c783a1f870b2382d1c108e1e470ba387b5c106e0b571d3c8db04b1455c9384008310c148666ed273287834121a157705c7820fcc2263c1d04f19824e3f0e0b47282289054108e17470495855cc3dae0b571e475ec4e141a09770ec79a0f2962708010621830b4ab866613050687834121a1e770abb8563c171e1daf05af87d7c127e173f0bde9604cc22708290669881b42ff615a90b9582c0cac2708bb048e5984e18860a8b22b18330c15a61ed30ae987e2c13ee1df70ea785d3c3ade17df0f9f821fc16861e7d28f19604e13c652a323dc9c04e148673e304cc82e24b70617c90f5982acc184e09271ca78211c2e8e0c230beb82f5c5c3d73e386148290cb3c61eb3055997d44729e156906118766410121773196687f22b3c70c292dc1820343b32575ca8f1c20a419a617fb060385cac2d560ceb05f58786c2e36169b05cd8256c117615db0ad482c0cf9c642e3a95191ee2f9c708f92871822d43c624e313db187864168a0b9f0f448241491c71f150f6a85dd2a1c708010b8f92d8c2abe17353db182e7c3e2a1de505f285a8414f17b638b04856ccc50679e8a5b1c212411e61eb50f3c82c542dce1ee704238291c3b4e09573b4199ee28ac749630f9b8203cd2c70aaf341e5258e100208293d31876442f2216a931818a60c9cc717fb3d1885cac1a0608bb0b8e5e98ece067c6329318255413be6c62a931da0f42d1e1e4f36315f18e169e0bdf341e5b18ea1460a770f4785d7c3cfa0c43295191ee4a0c61fe30ef1886b2a0c70cd30bfd87fec180e172b045585aac3af60afb0aed9033414866e432b519468cb7061eb30ad982accca460c9f1ca7875cc12561f1506118222c3f3e1ed7042482de42b6a483ca8d1c30a42fea09990ecc858143c0a15691fba97d42ad471da70fd39a344108e0d470f5985f5c3bae3324a951c290c3f0e164705a38211c3c8e17470f6b820dc16ae3a793b419628e111650450645855cc591d50a3b18185fec2e56088729919a0f418e20d370ec7879f48e4747b905a389aac2e8e0b573b415cc8ebbd21dc8a991c2a2cd07a084b0638834dc3b1e1fcb0f3e9488aaa4715e504475948e18860a430b45820cc3d660ab30fa585f5c106e08470f238769c3dae15573b418308c10c617730b618222c151a0aa30ffa8e9b2a447168b05a985a0c2f320d253fe182acc3e9617d7061b8211c2e8e15c7061385a5c3e4e1fc90be4859744e817fc3adc198a0ced0617c90fc48c222af8709310f8e59f0e120a3b6b171687ae43ce56bc38419856cc2e1e1695043282d6415f23b6aaee1db0f4185a7ac332e19e70aab87162f2f615970ed7ba1e552f615e70e188661c304618330c13ee72c30b175870ebd86699d2a1e99b0abd8717f7059b8573c185e56c385e79a0f2cd8772c32361d1bb4cfe97ac38b5e8304c108622ad06695cb0e10520a8b39fe82944ba0667033521826a412aa15550eaa82d542eaa0a77054787a3c2ebe09df05ef824a417161f53060385aac12f608430f9e8324411f26e432aa189aac100217fb060385cac2d560b2b0aed87604f28640ccaaa1c25441a4a45438bcc88492f2870c0104908350414127aed0fcf87c54193e15b30bcc96e0adc870c293b418e5842aae09990ecc8791cb48717270ab45a90e10020829054598c0c2ff61ffb060385cac115616ab0443829ac12f63d610bc18210c1a061f3d2d81831c41a6e168f0ec78793c169e1e010b148212c119663832b4192e0ab707475d10689c8f297077683135591ee4e905) (ReplayFast.packedGroup 6 0x1792a76dc20a414520b03155687e0c157a5adb9ccb8234ad5b72aad0fc152b6e3f5a795b05c985fbcaeb61ebd21398234ad9b708012fad85cac16560beb17d082ff410861e7b0555828ec165a08ad0b46875843b015f5b861d829ec165a156d042155d6e3d7e0c930f1287ef44d566c33110885a6c173609052b5191cccfe66555ab6adc29841a814d5b85738a2743b91555b8b028f7142e3d455b84cb85972f2b77f2b044c83264153216990f4c829d412ea1d75322d8334c2ff6172b05f59e96c13ee5f2cbd2dc2004e4b60a810b409466ae4b77c5b040782abc18de246cbe2dc2004a336158f05af8340411023400b22dc20a41516479b04aa82d542eaa0a770f4782abc3d5e0b5f0baf8277c3bbe0bdf05c59a46c2b9d479bb9cd87cdc101e0c6f2099891b2e737080126cd879dc2b1e0d0104408e13468014d9baacd827dca335559ba8cd8753c82662fa0bccdc5814cf720cb90ef28557ae337172b05f55466edd3615f705a782f7c3f7e5132b74dc20a41516561b04d48255416aa1755043b829dc151e1e8f0f5785d7c13be0b8b0ae79a46c19a63a110bfd87fec100e172b045582aac3af61f3b064d828ec3caa771b061682a4410fa20acbb8dc337c8e360c913c8d51c6e10020c4326189b46c3b020b610466877e472821db9054685b0ada370801057085a342d820cad0ec182bb2f2370d2510925646e2d1a1d80b48dc278c3caa3ead1ad691aac19be0c9106928f4942c0a0cb91eca5586e10520a8b26b587cf43b06158323f585df419ee164f0fa98310c2ff61ffb0b95822ac2d3608bb0ebd829ac3b361f3b21c6833b42eda3401046899fac1a0a0a85065185b0c159a4552b3f5c58c42e3947eb8400820a4f1d60cd31cc685fec3ff6172b04558221c3e76158733fa944cc18e216710f38834dc181e168f0ec78793c2fee1e55054594bac10961fcb2b75830b4c15556eb8fc782a441a4a0c931e9285814197231652a9154bae11961dcb04199a2aca9d55ceb8fe485f24181274eb8fc483502a9d70c0128c99aaace02578eb8400820a413c646c32899831c42ce21e71069b8303c2d1e1d8f0f2785fdc7d5a46ab0fc78795419220d251e928581419723165044785794709a095aa6b5da5acf2d65133063b82bdc82d5796b8b478793c82d5696b841482a2c3afa0b7d337682e0a82d708010414951ac13221d910bc8824dc116e0977059b9bf741922626b06698278cb555626b8bfd87fec2e5608ab3d7987cec3bfa67f4aa35d44cc2fee1e550638834dc181e1d8f0bfb95aac3f1e0a9104be98eacef5609e338095deae19a62aad05c18340cf46251ed0465820ccad0636c12dc158eae2d161dfd04c19c04c13c636c106699e8c43cae15570bfd87f2c108e1e470b9587b5c106e1d871d3c87d2c14560ab30bd985c2aad570c2d39559eaaa8d5721cf06215eaae19225aab863e9c04ad55709110ff083502e55709e306698aab42ff6172b0443879f491560b8306819f64ca3da08cb04199a2aead067682a455c77f4f4621fcb3055d4a8c8f725222bf95c200410525dd32ab99362c3d0209810638829c42ce21e710454832a415520d37060785a3c3b1e1e4f05a7878042e02162905949ae2c2caa6c2b04f18334c555a17fb040385cac15560bbd0443827ac84561e950b878324ced0615b32ea995a0c3d7a08cb3f69508ae2d921ebd064998e4ad8570a8b3be5832543d2a088f0b87980acadda1dfd337687e0c1a0665b4b015c7cf43d7a1f8f2b519464cd8667558bbe5deb2c53061f8f21e59af2c3e7a53cab5e5c5b249797084339e5cb2b413d553cb855e99bb4cc9543cb8efe99bb47d5a35ad05de91cccad46519336199fccc1a1e1f530bfd8201c140e172b0555826ac110e086b04f585dacfb260cc93aa587782f5970cd314a88aab4551a241d0bfd87fec100e0c073f1985cac11560aab0b5582ef48e6656a30b3585a6c3fb608bb04838761c16361d9b0f2d8781c10d609eb0aed9464c199216c90b3087af4c726664b0efe87a0cf462654b0ef09fccc1a1e754b8618894f43d61654b862185b84b4960d050498894f43e3a16cd0b2189fec2ac60b330fda827e43f4a1e85041c5992e2f06090306819bbd2b4970c430b4582d4c2dfa1dfd0f419e8c43f960cb50bba9af0c145616d50bd999f0c3e161f050f6b8275c108e0a470beb8335c2c6e3a790fa585f2c2ca60a230b6187ae45aa2088504fc5ae2e137a0b950b6485bac13d6172b0555875ec100e7bf2a6c5c20a485161e290494834a417fa768aacc5c77841391698b856482724192a0988a8c5c3004db0626ab3f45c344410220d40b745c2bc419e208b2bb45da674d079568b861485a2c2b8e1ed705d88342c3e621d730ab49bc043e95428b84008310c2caa448b0f068243415861e7733b95122eb11666ed1eb05622ee1161f3734b15222e192a70f2b845c20a415165bf304aa855543aaa17550f5785d7c13be0bdf047c9ac2c192a71b8b585c7e7cc21609e33b418334c3cae155706038211c3c8e16ab0f6b820dc2bb60bbd04798e9e4819a170b0f4a9914ac2170a433c058307c3ea617fb060385cac2d56171b05cd8576c168a28912066858c4197216790f4a8218c193e0bbd239995a8c1a4a0c23049c82012f01716250f3c87d4c3ff60c07045585aac3b3615db206687a54193e0bbd2b51820143ab23594bdf9cff8419a55bf3b41e8200410520c4304c8856443b220b910bc8824dc116e0c7704bb82bdc2bee160133769f8cc177a52a32979877f4f5e6172b05ed85cec2ff608ed066998c0c1246178cbd79c2a2c1176088704258340c2e3952f3b3fa8210c2e761ebd0b9582ddc17361fdb045d8324cd86636f7239995a8cfe6609b6b879c200410520c43062c85964155e0c6f0ad485cd4111215e4b3b9c2d7c3c7e0d01044099bb4cc6263730f419154ac6e7402d0bc185cec1606172b1a00535ce6dda3d612732555ce18860a8b04618330c15a616d30f698274c2ba6178b0fc5827dc3bee1d4f0ba7875bc2fbe1f3f043f8790c1686)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d678600830a414860d0d0586875dc2f1e08df061f82cfc10820bc30f4f99b1c3d5a0c170f0b8245c108e0d470ba38349c134e17d70f138775c10ce59531d3c85f243f920c8b0ff8825942ad21d891cd65d19e74f24866aa33c7a442d7d64678f48826fa88cf0c8b3f839a19ab0cf0b4706a05a19eb94e0a42a433c5a2c11160c8b0eb985acc3e957fa7842385f5c74f16fa7abdd830029f4f17d7041b830dc108e1e470ba38309c2c8e1f273ed35ce9e108e0d270f2b9689cfb4f0c01061485f243f920c090ff88ae72cb4f0a430fc382d1c108e17470f6b82d5ca34f698706455869e3b3e41a785219d29c3fea6aa7305387e1c168e08470ba387b5c16ae5ca6b553c290c184e0927042385d1c3cae0bd72e53c222c1916177339dd5d29e18020a4320539829c184e1e273453c211c1a8e1e570fd39189ac14f5ceb06005029e14861f8705a38211c2e8e0c270ed387b5c16ae1fc90f02824e412ca0c230bb987c2ac64f0c010521859dc131e08df0fef87b7c15be097d069285e6414ba3fc11ed0835043f0e0b47042385d1c3b4e0c1705ab85814ac4f35413e83826b28c4f1e051baa85812b44f09270ba39e61a944f0c4305458764c1326084b21a88298ccf8e0b870bc3822ac2d56093b055d8b40ab04f1e3116a35a09e3af6177b0b9582aac14f61feb13435ff1ecf8e16c2afe3c2fdc3e9e17bf04df834946b5d67c796fe8310a8f8f080106218216414b2090119a45cf1e3b261dcaa9e3c200410520c430f408260414e216710b6185b2463f61d7aa2e3c5a2c101a0cf52ca982c9c3e4e0a470ba3878dc186e6250af63c211c1a8e1f870fd38b872ad8f1d93171e59b1e12fa17cea363c571c178e08470f2387e1c3cae17a73f9958b1e12fa0ccea163c5a4c2c661dcaae63d5344505d6cc78b458769c2f4e08470f2385f5c17ce3a7929dd5a31e2f7a1736a463c5fec180e172b0b55825ec75b97f47863e87ef43f9d6f478400820a42ca20b690ec08228415917b478400820a4151671470f4587b2c2ffa0cd30ffd8201c7cce08ab05558206411d609eb051d82b24195a15c105f85c51e10020829046985fec100e172b0555833ac50ba09eb051d828a43ed208ad056487a84131172478600830a43c8209410ab8875c416e217710634829a43e9e2aad042185bf4177a73870f4a87c3cef0e76830f2b8211c2b2e15b305ee5de1ed70e15b325c382d9474f23bcf06735ae1e2bea4b878ad99a112e70f1ff70bcc87724184e0927042385d1c3cae768338c39e61c3e1d4587b78387812f30f0a4323ae9a61e2d6609b3399d5c61e3e2a6686a8c3c884487f561879b7687e0cf60e7efb1f7d5ba1e151608871db5832d410956687ac3d8323a8d0f1ddd04268293ab50f15970ecb8211c148e17d704eb90a1e74f2088b064587accee0d4c878bd19dc1ae90f08290545833a416da6706bc43c2b043b01588784148c27459394887842187e0c13fa15fd11088a172fe0f16b31ca757c1e2f4640d0b783c24e416f20c22bb83c290c8e66312eb383c7b2c3ff947078fb08d2f2f60f5bfb042156c1e14860ba704eb82014a60f0c8b044582b8c591d7d078b718308aba0f2dfb3683c2074f8794d07a11e8334aea0f0cd3388e823b2ca0f081d27325141e1a4e17270f938211c3c8e17470f6b8555c186e5e06bf03dd81c9c0d5e0785218795481754e078f2a989eaec0f1e5536295581e148636c10f568322c11161eb32503c338c184572078b1a82024e80d62078f4182472840f0a8b042585e4c110e172b0efd5d01e18061de8aa03c220c2ad1640784148276c18f61e7b0bba85e0c15d21ffca803c5f4479ed60079946828ea800f6f7b04255ffee2c6a1568affdc30a43e620bb50ab4858d4181967fb845582fec2f257bfb9f338234ab7f70a8b21fd85cac2ff645fb31fdc7b2c19a543fb8443820a4151608430fc19fbec109671fb11ee517ee18861dfb0bfd82c1c522e0cd2b8fdc5864159650fb19568302afdf70a8b04158234c6f5a080abb7dc7ff42e561fbab37dc24446c5146fb84238599af5f70c43153682a2ad5f71ec939e587e0ae5f7429d0b1354bee19921ee504c450bee2f922b8d0bc483502d9f70801062185fec100e172b0555875ec193616c3042c82fe2e1f7095d0ffe543ee151609db040385dd413960cd2b7bdc5cac110d4f7b8406833d4b2a60d27059385c9c108e0a470f2387b5c3dce1f6721bdc23cc122a170b0ad987c929af770133abdd85eced05557b8f5a966eacaf70c01061487f242f920a09040482e243f123b00b0bdc300418521e570aab82d5c108e1e470ba38309c2e4e0b470fe485f2417121f89293dd6eec2ad1627b8600830a414865193279d87f242f920a090404835042b1254baac3dc290c184e0927042385d1c3cae17d705eb8e9e4111631cd0fb98308aaf771fc90be487e2487765bbb8bf883502d777084904798ab32e77709b3061154eee181a1e350fa550eee18020c2905c487e242ad26ebb06a0556ee100215b104d887f447fd959bb8424823ccfc7617c906138211c2ece16e70f9282452dd770d270f9397d44108e174704a696a72f5770c2905a985a0c184e162704238791c1a4e0bc704cb855a42cba1f310fd8552ee2ad20d270b9387c9c108e1e470ba387b5c2aae0c37205dce9e419161eb305599ccea9e770a4306138249c8eba08470ba387acc15661e57399dda64c1845533b8521820243f920c27049398a0c108e17470f5982acc3cae0c233b419a64ad27717270f238591c2aae47b9209ddda0c471d7e3b8b04856cc109208f339915d8ee2c1215b3295198a0c8f721fc8ad1dc5a642caa4adb276d9376cb8761ebf06499ff6ab8770801041487af41086403b057485dd42db609db0b9582aac165609eb1fa28ef728077206d17d05ff6e3f7a26ab160885cac17d6169b05cd8256c5f4256a33eed85fbc120a6c332eed87894aab57ddb8eea8ae12bbb7162536199e66a9bb70a7b0b3d825ec2af6172b045585aac13560beb05fd8301c3bb62fa1066985dd43baa) (ReplayFast.packedGroup 6 0x734f85098c374f7cd634f862e92f9a869f0a5d10ee5f53e182e0917042385d1c3f0e1e5704339ee3a8a9f09bd05ca8f99cfc9e4c4f053d85cac3af6414f9ff08234afc9f0801048087c04d49e084311ee85cac3f5616eb0ef08ef72d49f0a7b0f3d85cac15560ceb0435827ac13121de10f645313e151609bd05ca8210cf0ee17fd19365613ea5ee5d8f0efb85d3c3ade1f3f0f5f8557cbf1f26ab349993e3e11e6778f9eff9a904f71d678f86009163c14857b8f86008290c1a4a24ad39c7c581416f21d791e7950e3e3dae5ec70eeb5763e8e66758f26c7dd144aaed758f86008290cfd1e458f868682c34187e0a5f16d587ab411e60c171bfb8785afd1f26ab2b519aadcb50e65f72d478d6ac891e4c0f045756a3e18020c290521855c42ee2084f06478becc1a4a160505bc8308c3d66164d0bee5123e18020a8b1ad59303c2cbe0d25125685814a7ce1d5938db8227c19e209d533078212c1196630f36879dc1c2c9a0d39327b87ab2c61f08333907829944192167ab687c30a42d161f0b18039462c3dae09d70aeb8211c148e1e47069385f5c2bce0be70ab48e9e49c1f1f4b049a85ed41819660f844382a1c2e560aab0b2d8316c650d720f841982accbeee0a6504818596c6cce1782a607c290c11e65d33280787c2c11161eb30ffa8308c16f21604a807c300418520a430f6b8275c108e0a47069385d9c2dce0ae70ab482924ff6609150ebc82de43e4a0d410611856cc8bce0d090f9c87bd43ec965f78600830a414860c410fc8821442eee1fb71ad583494495a160505bc8308c74de35410b1c85ec411ee1eb7062e82ff41726768aa97bc30a41486168b0ee982f4c3fa60bf70fa798ddc3abd64f786308350289ef0a8b04258221c150e172b055585dec6b5a2c10a07bcdbb460397f77a732823dabeef0a430f599dc1c18461dcd34c987ab42e8e0cdd042b858f296ef1d5905325cdde192616bea9bbc7b5c2e1563778f8587b5c108e0d270b73855a4136a25faaabbc300414861e5904ac832bcf80a0a04a4bbc769c3f4e084706a385f5c3bae3a7905855b9de3aca77390f855d9de13aa1dd50f97824bc3c4a53e6ad3bc340c3f056a7797e78200294ef0a8b0678827542eea4c7706658764c2fb20a64a63bc2a2c10960b330f9a911de2e4a1fa4bc3bc26f47fc25186b43bd5cdc105208431dee833a413d615b10555875aadf6f08b327dbc2a2c1a06084b0bea8772c2eea16e92a5b9c2da976f0801041482a2c3ed20cf10bb4823c4dd1617830bba87604185678fd042587be43b961d93041c5c6de192a1e95044f586de10021ec904e482284f10d6eb785458340c109609cb0fa959ade4d566c32a35bdb2dc3d92351d0eb55aade182e1e1704238351c2fae1dd721435f2de4d566932ae5bd585cee6d6cb78fce826c2996f1ef91c2e82e92a96f0801066485ba411421d81297d85b043df170b784008764c2b2609050568876b46dee0a011eb75dcdea2ae4a96ab9bc29ec12f6172b0b5582cac16d6082904d8856c4de8e0ce925e55f4de3b4e7fa706455b4deb1ae65d72a1b829ec2cf61e7b04bd85cac11560aab0b5582cac3af608eb04f582dac136215b13e1b918dc155e46aaa31bc2004105215a9334b85fa4d5f60ac90f4a82b0417e17c378400820a4125261d70f809bd1aa86f0801041487e0c1086503704949875c3e024916a81bc2a2c97ae0aaf0ac591aac3af6172b04b587eec2b621ffd3a4387eb4d7af081d3cad52f5e105215a9050c826c412d6156b0eb585cac11560aab06759655acbaf0beb0b95825ac3f760a7b0bfd856c4e2ae0842b0ebc20a4145252d70fc18210c19d215b104b5855ac3ad6172b045582aac19d60beb2cab54b5e10520a7b0f3d825ec2e560aab0b55833ac13d60b6b0ad882da4d31558d78400820a486ae0aaf0f808bb7414f61e7b04bd85cac155616ab067582fac13d60b6b04d894d5c14520af134c554d5e105208310ad450d5e8d561d7b047d85cac1356096b053d87aacfc6655bb14d75655e2fb609eb051d9665ae2af74870fa95455efcae1d6f0bef98a5afcaf4e57045b831dcc52d4e57b32b87e642d5e6296b32bd695c2f5e0adf33cb5695e2f3a1fe30ef187af4e62e6457060785a3ca78e17150f4a9e05cc6ce170eb22bd3e5c12aa1eaf05af91aacf02e16550ebd98d9c2e560c9f0b6d87a5481994f97bdcb876bc3ebe6797bc0b91e5e2caa52a2bdcbd1aac3af60b7b0bbd9a09c2e5608ab055585bac17b60c3b053d82bac3fd60a87042191a5cb32f0801041499a5c14520bfd0fb48ef7415920c9504c4828043d421f8d0b9659a5e475a0828a34bc20a41516301d1b4e5aa5e192215cea54bc3244199e1dcf314bde05c2caa26aabe4bc2954e92e0c0f0b479f3f2e92f44970fcc85abcf9f94497b98b9f45c12aa1eaf05af8337c8f7246ab0b23875ec3c8e6367120a85cac106e0c9f0b6d8e9e4819a1f1533c287e7ae62f1e3f055f8f584755a46aabe8bd345c3b5e49170bd75345e8f721f87042387b5cb22e0adf13555645e922e1f5f1bd55245e8d561d7b0bbd823ec2e560aab04d5825ac3fd61eab15e75585e2d3274172d0b9e85e1922162ead0bdc85ca42e0c910bfb5c85e19220b36a90bd505c2ef60aab0ff583244d82f15cf0617891b2e82f0c9104675505e6d4646ab220bc3244179d7817bf4583002b02f0c290b419df9a902f0c290b41820b42c7a0d3d068c82a0abfcf1ec91dee820642b5177e785a6857742fba09e90f015ef9e104a2cdd30c35af9ed5560c00a5f3c7b34135973e7a6738290aa7cf0c0105219179c88ce3a79069585f5c729e08470ed39189a8bcf0c01052187b5cd14e1dd6a4f3c300418521f91062882edc3d6e1e25061c820d4b9c176e78521820342fea5953069385c9c108e1e470ed387b5c2aae1e050b028222cbe0e0c8aa673d839c101a5953069385c9c3e4e08470f2385d1c3dae155728d35839e9f4e3a7932d39ce9c14860c270f6b9f69c191617270f93826cc2d661e470ba38555ce67563678b2388334cb4d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x437ad600c7744631a09f50ec27d00618020a4304d68305c2c2e1e17048b8211c3c8e0d470ba38349c134e1e570beb82f1c3bae086714769fccc74f21fb10b028222c17420ae30fbc5bffe2caa461f064a9fbfc15a61df70ba7875bc2fbe1f3f043f87afc3b7a51932d2f95a8c8e667cb721a782efcaae60b930bf782494d3ff0c010521892b42c0a61ff8b1c828e476a97eff85de9637c8bbe75df2fef8300414867cff068682c3411be0c3f059f822fcb4be2dab0f565f3fe99fe16910bd7910ba99ff0c290b459a5fcd77e1f7d047e833f415fa1ef70aa7879bc18fe1fa905258252c2d7e5d6f069287eb4f6fe64bf3aa95edfe14860b53062e98d3c3d9a0c17048b8211c2e8e1f87064b8795c15ae08670b4e9fccc2c0a08e30aa95a5fe1852168b0faa8335415aa167704c7826bc3fbe0adf069282a2c103a76af0fd690d3c182e0a170f0b8245c108e0a4706a385d1c3f0e1e5705738775c10ce7f33308f85814143e0cb9059a85dd42db615db0b9585aac2d360b9b04438301c128a08d30fa993afc12096bbfa6df82dbc2f5e5a5f31a790d3c10de7c3d325f9c7429b7f081d24df95afc109e6ab7325f90d3c9cca0a4ea4dfc26fcd4be64bf0eeb8351c3c2e434f273285efa9d7f1d931fc39289aad7f0c430545992fce97e1777135591cccad460d253f99892b4a7ce091f0eac9d0fc133d74bfab1f9ef3cfeed64bf84008310c15160a7b0b3d825ec2af6172b045585aac1356166b042d8256c3af608870ec382c6c3cb61e070ac38301c3bb608d3209f88f74109617d51f4385dd42d8666ed059a8318c2cc615931501824c414020c89253b8fb72827f0c430f9a8340ccdda67c70b1190d42ac7f0c43054589aacd56e47332b5190d3c9cca0d253f99892b4a7ce0d1f0eac8567ce87f0b350678827542eea1edb0aed822ac2d561e5b0f038301c11a65ddf053257f7e603a28dd053d859ec3cf6172b045582aac17d616bb0add821ac13d61e5d3a9750f7e17ee782f0bbb5777e3ea61623066582ccaebbf674f04de9c33c989d45df8fcc832dc141e16af0ad7829bc2ade0baf0b4883494103a42df372f9db7e869e0a5d060b8585c108e1e47069382f1c51da08710f688cd7285bf157b04d58776c4d567677239995a8c2eea7f33059a82cbab1bf080106219397c3f320859062c82964196e0a0f0b57856bc14de156f0f8087d0c175e695f0b309057c14f6172b0b3582e6c3fb608bb0b669aadc869e1faf199187cd41a0628912be15a57e3df20c9b0555879ecf96e415fb55b98d3c869e6e5fa73287eba9cbf40f7106e891746dda625f04de9cd3ab4bf639f0b455a97e1486168b0ee982f4c3e15625f84149e67c17fa1783298f8d6b410260be30ebd82dec2ef6172b045582aac18d616eb050d8226c2db6160704c39e47c3cd60aeb0bcd820ec19761e9b069d82a1c2ed209d537db58e7e182e1e1704238351c2fae1dd71d3c8222c1916459f8eb98da3af33f0801041492c7c2e560c6b0b758286c1a36089b0b2d85b6c2c0e098716088d6b410260be305bd85dec3ef608ab055585aac3cd60aeb0bcd82b6c10760cbb0f4d834ec150e0a5b0ed692edc19920c890ec099c7cee3e1fb5057485f549f6e6406bb8fc5dd4166a3d6eb38fc2ccc116617d5046c932dc2ee94b1f8ebd8d6b4a63f08d304008201c15560c9b0efc927442b7209b9367d82b643b01791f854585b6c2eea0c2b227b8564c5d59611f8521827543baa0a9f0577856cc3aca1f0b0b9c8c4ba8c3f0c290b4582ef4fe5e60af34579d9bc2b2a20dd122e9b9bcf9de6f2f046a833542cee098f04d78237c10be08f324f79a4cce7de0c1721f78211c2dd615eb0b7385cac2d561e150ebd82a6c197235ad0efc5cfbec69e434f26b987b7a87df0c170f0b8211c1a8e16e70eeb824543e1617090ad98332419e20a9ea4f7c7e1c188e0847052387b5c3dce1f0b048a820cc2b661709054f833c413aa0cc90b7587bac2e5608ab042d8796c88ed7cef86148290c2d161f7d047e833f415fa1ef70aa7879bc167e0c7f0fd48292c12be08f331b79a4cc3f0e0c4705a38211c148e17470f6b85e5c16ae1f0b0b1e87acc425d636faeb787eb4103a4d72aeb7c2d4c3b7e0a5d21a782134182e0a1704238291c1a4e1f170ecb8335c2fda0bed2e488de1c14a56e6f8b5f82b7cde5d766fa33785afcccdf0adf3117519be188673af379787bdc2a9e1e6f059f831fc12be35ab06929f53cc69e434f0edf9fcac9cca2aad0ac982e4c3d260a7b21a882fbc6646172b0b318298c6f1e0d030b35822ecdd0e1f1d049885f44124228fab9d7c300418520a430b4587d5415aa167704c7826bc11be1fdf042f8d6ac1a4a7d4f31a79dabc14ba35410ad6826b4149a1dcd05e68f6a2ed5f0c430f6f9fcac9cca159305c987a4c14f62aad057785cac86a2166b045d875ec110e08630b318fef484226e870490824c2d15f09bd05ca9cd3cfd9e454eb057c5abc14de6f2ebf97c5f7c10fe6f2f85459613c3b161fcb3ce79ecba8e5f1d8733e35ecbea85e0a7b04bd85cac2d56169b060394bdca08a5c5133c7955dca25d752f840082af42bfa0af12c439af2c2eba0cc1059087782a25f482f2b519aadcb50e47330fd6997dcb51e7f33040e9fcac11a64c0f05c987a4c103e09051b0f588be2cbe17af061f85ddc109e09bf1ad5960baa85f482f05fe892f2885f2fb31ad55e0bed56e634eac17c23cc4d56778ea417d9f3c2cbe17af061f85ddc109e09bf1ad59464cad464733260759f3ea5ee16912de75ef3ed56e434eade7d41148e66678f2abb95a8cd56e5a872d47997dc981e434f0f2f5d73e18020c290ab885dc48d0d79cf8fcc832dc141e15af0ab7822bcbf1e0baea0e7da4ccf71d7ecf84008310c137a0b95386787e6410b20c59065b8283c2b5e156f048087c04115e0baf32678284c13f27efb064d8b2b43f0564cfb52785a4410867d4f05fe90d3c3f5d70cf841482a2cce9e1f8304219461c18560ae91ff08aeb42ee9674f853d825ec2e5616ab0ebd8301c829d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f870b2382d1c108e1e470ba38769c3dae083705ab8581416f20c2304be8c733e4c3352516a86c98612fad261ac3da948324c30a430f02858145c3a093905bc8b6a378c3eb4162909150c2b9dec61864a87c542b9e0c9f0f48825f4e7cdd4618423a51863b4e67b8f230d7f9c1051a4618fd69b41b88c30c2705138211c148e176705739ae53d0c3e06106138289c108e0a470bb3b268415ce5b94f030c77243f920b890fc49af9c12228ba10fc38251c186a084706a38339c11ce6b94ebd0c895c2f9197a18b4985b0bcf43318d052eb0e838f4316e70f738211c148e1ed76cd066e862d86eba18fa682473574308cd0ec072e86b4be1eacc5d0c300476020c28d9d0c30043f0e0b9706a087e241a79c3a18ae382f1c108e1e470fc38795c2c2e36c110d773687340236c13b6f7d6863a9a1e20dad0cca3413d5d5a18492827443b09e5a1852185a2c3cae17d7061182ecc3e95d9a184ab87f5c6d827466d4d0cca342f75c9a18b4587e1c2faeeea135f39829c146a40612ef4706861486168b0f2b85f5c18460cf30fa57ba8618520d270bb3855a4b2a608a505c49356c16c9e6a1842394ddb4d430bd1390371a863cae17d71b608cc9375430a2705238765b3543080d2ca98bfec2e15caa18479821241229f2a1a003829eb6543084927bd9f8eb254308d37150c301c2d56097b157b60a8618860a8b04618330c15a616d30f698574c2f161f8b0efb8753c2e9e1d6f0bef87cfc10fe1e4304c5b2283b14336c1054889d43d14316b15450c75a4dffdc8a1c890858bc14aa7a175f9074287fe42757b2ca9a82862e4e1e470aab9da0bfe4376e727036fc87c642b320ef90e4c85a6419f2186138f4a5ee41af21b0bd89aacdf4ef72185218309c3c4e092723ae8211c1a8e17470beb87e9c17ae3a790f0285814be0e088ac590c30046eaa0a42d990c5e65a6430c7d270364c8618fa76e6f190dda0c3e260d130f2b8555c16ae08470f2385d1c2b8e0c270b538769c2e4e0b472ca9834950a41a521a17d830038a43470704006148618020c29063e9f69c3f9217c91844932f4184215890ed0889fc1171912184a4b6f042e2a0c950f4a8557c173e97c15710678863f7a636729f36b8871c420b03356d638861052fc211836830a42d161d690ad98349550427817170e8769c2f4e497704238791c16e60d270beb82f9c3e96156914768e9e4146a39dcfe10dda0c3cae09570aab8755c108e0a470f238351c3dae1ee70b93820dc11ce3a7904148c1b418521d690ab482ef5a201a821861485a2c3f0e164705a38211c3c8e17470ef387b5c2e4e083705ab855a451da3a793b41826d41616f7c1860682dcc146a1f4acbe0c7cf43d7a1ebf064995a8c8e6652a320e776f07a28216554ae07af061052fdc10ad482fac3fd6172b0555825ac2dd60cab61e0c56c4c36e6cb6fee0c20a5eb821f83357d825ec2fd216ab05b59b2dbeb830829040c828648d6d95c18692a35054582f1c13c0b82ef44d55b9c1853d879ec2e560aab059582fac13d65886f8e0fbb043e7a1ebd0f5f9db7cad4652a32399b3b04177e69ff79a09fcabdd83e2c1040eb9b039d831fbd062e87b344d56634f3ea7bd003cd830b032d1d87e0c116abb410b9a829ec2e3e155f0b9599ee411e60b2b1effbad043f7a1ebef160cc1b41051a2c186499da0c3d7e1e5704ab8555c16ae1ebd04238291c3c8e17470ae38779c3dae1e370b93820dc168e3a793c0b8884418520b2b05f58256c3c7608bb17d082fa42ad2b34105dfaad05d682bb412f198557c1852168b05de823cc2e160ab30fa587c0c2b6a0c0d0f15857a410e20a9d05d86ed06105216190ff49abebd6833f4504006ad0653ee557304e8bcd06172617eed9a0c200410521fad4e20857443b5a0bb10581968ec2fa21fe9068e9abec3e422f44c6a0c2fd451da0d270b938211c3c8e1da70b238555cf02e76833dc785814fe66155f065c85c7c166a398d0ef27450610520a290eb485ac41a4aa581040087af5a4820bbf05fe88a1c10860cd3053d879ecd9b6172b055582cac13d60a3b1fa2ae90610021ec9065687a84b235aa418b938791c2c8e15573c0b904eba48316555a20649061486080d14768349c108e1da70f6b94c1c2c099c418f2b8555c108e1e470ae385c9c7b0db4418600830a4177a52a33c0bb0e05770276830f2b8255c2aae1d5704238291c3c8e0d470ae387b5c16ce1ee70b938299c106e08e71308855a474f2d1012d1d8557c1a6a0b350b8f87cc41762268f0f6882c141a8209790b626ee06a7ce56a323999303cfe660b9f0aaf85c7c19e209d50fd282cd44f5a1e5ae1c0c290c101a28ed069382c9c2e4e084705238791c3dae15573b418222cb60e4c87064569606dffe09e35cc08324c3d7db981861482d4c2d060c930bd7830fc2d7e1777042782b7c175e09bf6a40832fc17fac281414083494ed060d1304f78795c12ae155705ab8211c148e1e470ba38571c2d2e0a970b6b85c9c162e0b470ab48a3b4175a78174f0085974116208835e4082ec385031595508060a06555ac10104216f20618020b530b688350482a21fcd0eda85ed42aa6099cea40c30a42d161fad06929da0c2caa0d130f2b8255c2aae1d5705ab8211c148e1e4706a385d1c2b8e1fc70ed38279c3bce15970f6b828dc2b4e1ee7040b85e5c2e4e0837047382d1c2ad228ed1d3c9e05c4c220bbd6880af4044d1e1fb105d887b443bda15ed04f6a8c042b660ab3270768c06ad061fdd0be5828d41611bd018600830a42fa20b190f98834c41232171906068247c3ef20d4104168923c3ff21d4d059e87c1418421e390b05824d410061fdcf880c75349782091ee880c7e5538019101843889085b801a1019b76ad80382033d410bfd85cac1656095b2e246780618020925043887ec42da2f6018698835036c03663114a89bca32c030a5d0556a9806182e161704238791c1a4e0bc711c36680618021e570aab82d5c108e1e470ba38571c182e172705a382ab451da0bcd0438b70063da20d40ce00c26d41492) (ReplayFast.packedGroup 6 0xa8a1057887da416d217c5063a85e347ade1de50ed6821cd92a20aecfd98c20a4103217e90f8e66cc618863fe1432885d4c1816a551059187ecc2d859331861485a2d626208d5066a859dc131e16af0faf8237c3fbebcd10b48859543cf60aab04f587b242e12ced1042f823cc122a16e70f738211c148e1da706238255cf71db13184008310c11f20d250b48a48c4141a1e0d0486855dc171e093f0b9f8250c2e86ca31053d879ec2e560aab0b35822ec13d615fb0f648784c11a617c5606882c7394636631051f82ef414ba084d66d0648c610020c435be88316414b20cb70507856bc14de156f06a187d0c2caabcd10614829ec3cf6172b055582fac1736095b04f5857ec3d921e130b848234c2ea617c50fe282cbc125e238f2e1e8a3b43b4e25af042387ebc2dcec9516c4887f2c3ad22bc936636df46103abcd1053d879ec2e560aab0595859ac17d608bb0ebd8221c13d609c90f6485c24177aced161e8ae744117efa50e1e8c30a42d161f7d047e833f415fa1ef70aa787ea41496165504af975bc11e6ff51049e85f14172ed461058f6e7462caabed106148290c2d16168305e985f4c3c966a5f297b87b5c3b52084705cb8295c47fdbed1fb68a6b448e665a872b5196a3b9da308890644af543eda356a3355b90d3c11eeff510be287f142b6e49e733dc8329595a19ad1935594f9c9f1ecad18400b8b443e1208890ec085bc4113de2d18414af5442b520c8906788227b79a308430fc182c0c1a0623dd0b9585bac3d92e4610bf58206c18369c51045585aac13561e6b065d82cec3d0e8a50d468c20a41886bd51040c8e0f43e39d0d1862187a4d92a227fb0b6170346100208a167887fd4610020c43046987d4c2c46435105c98564c7f7a166304509ba1d9e21e751853d879ec2af6172b0555826ac2cd608bb0443827ac3bb60b1d048e9badc3d921775059ab3c4346a30c9361a8c7ef5f4a183518b268ed53faa336ff0bd86f54610020829053d879ec2e560aab059582fac13d634ed0ec065546160e719b58886954615160a7b0f3d85cac155608870b838212c19963546e4a8c2a2ccc62159379506c5462caa0b031ad5988bc4d5653e704cf91cccad4669ff3f99827bc123e1fc50f6a82cd43ea6177554508764c610e16dae328c3095302186519ff08202bf4a30c01052183434161a08df16d58595597418a51840082a2c1a0666310425876b43d960b1d0fa9822842f8a0c2504986714610020c43054582fac2fd60c1b0b95822ac135616eb053d820ec3d0e1ec9042187a842d9a0a635428c340c74061752c428c200587220beb0ff58306c2e560aab04d587dac2dd6165b061d829ec19561e8704e487b25f62208430fc18ef75b722d91163c8c32b4115a15c10f5087603b72308010621821642cb2090105458340c5dba084b05f88572c159617a4e1c8c2004188699117d88bdc443f320c59052c832dc141e16af0ad7829bc2ade1f017b4899a5c151616550692a7a45c8c209c9053d833c42e561f2f0443856cc177a679729518340da922084b3b418232cad059e918b75827ac2e560aab0f3d8a33bed231f83357d829ec3cf617090b9582aac2cd60b9b04ad878ec117609eb04e4b024413c61655041483495292278177a48856a49116d8915da085fa4115e16e70fa28211d28c20b2efa48c33c43e5ed49185de94f9b29230c47052387b9db1220cf10f9782ef4c6cdd8918414856a49116bb410bf4822bc3e8a0b2f047987ad43cf20b14d048c3094da6dc09186568234c2ea617c50612b3c442e3a0c6d0ed673c46105217e904987dc461886eb116c8887e0c195a08ad0ba985c8d3a21fb1184008310c2c1a1e0d0b967ac4618860a8b6c88832b4115a08d30ba987f142e469d110421b91842ada1ecb33fd87bab3a230801053d859ec3cf6b9c10b95822ac15560b2b0bed827ac1392ba410ae087e3372230bbd3b9b764463fc67b96cc88c28ec2c760aab0b55879ec2bd6dc10d888c5c1c3e0e0aab04d5879ec3bd6dc10c088c30048d8e238f2e1e8769c174e17a704238291c3c8e1f8704638329c132eaa1106a082cc412f20bb11e3f8e6a42b0a22d0d508c28e4cdf5ca118eac82a1314230cb90b027c84614fa5192d908c5fec100e0c070b9582aac2d560beb04f5825edb823e4610fc1670462c0a8b210f026b0463b7a76dee608c56a4116a1774fa08ddb9d5e41b41186588f1fba82315c71bc7b9046108e1e573b4171047d6823bdcc208c310c3c7e3d611d5685b0b3023687775e07a0462d221ebed408c324ced060cdf0f2b8255c2aae0b570bce8211c148e1e470ba38769c3bce0a370f7385c9c106e0b471d3cb1f84193ea7e11476884934fc30c25607071f8618020c290b45b17843ff21d590f1c830e41a820cef0fe289ec415260b930b6fa57859bc21f750ada826d43e9615690b598580c2f95cde18b4583034146a1f4b05b9a97832bc30cf50479a97862c920b14e2f0c32e43cf20c1f0be28b543b3c30a4360b0a5d8419be179d7170832e43af20b790f3c8307c2f8adae15d708573c2d328d610ed387e9c108e0d470f2b8775c18460a23793085cac2db640cd0f4aacb84193dbae1aca9b2b83b5c30c01052185f5c6de60836e570ce9e43cfa2f4d69306cb8674f209b3047982c2bc5c30a430b45858143b4e0ba70bd387e9c108e0a470f238351c3f0e16e70f2b85f5c15ce0be70f138a3b4424a1e990612b438474f2fd6105b987dcc3e960c2372d0b8d83a1c30c9f60708573c3cfaa520e070c7af43dc21e95206685b6c13b615db0b9582aac2d560b2b04f582dad87819761d0b08573c2d321d9d46b08769c3f4e084706a385f5c3bae3a79053e8c73419163dff0559b0683c6c30a35049c87594182a0c0cfeb0c5a2c92ee16b30fa5856d4181a16650f0a635863c0a67b90b02a49843ab20c1f065c875e416f20c9f0be28eea43d2a40cd067785b6c3db6172b0455bc9843b360993054268586b2a6f660e0b0c300414860d270b938211c3c8e1da70b238555ce71e1e04fb30c290d64c2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba73b41878132593a2c97164c5e644c01a2c98ae382f1c2f8e08470f2385d1c3cae17d70aeb9da0cbc0d8cc9e23087f23e99317990492b9e83a9931fc95d5087773c9930c01061487f24184e0a270b138211c148e1e470fc38349c118e0ca705e3a9a84176215690698835041472f5a0ffa4c3004185252a35da485e649c0e533b0be487f24ed060a090aab835043c8e15892d2161d26ed067550fda4ed6841591bb498613b90453e419b49babda7c842f921fc90600830a417121f891355949ebc6930c010614821c4698215c706a08211c2fe26532f6a4c278cb96dad498f6587d4b9a930b8945d06352617aa73c6faa4c300418520d255bc4a85253b129e490b2a825042ae21771052782134869e0a1705238765ceb9e17dd0401b85263d663e2ed0a4c300414861e5904ac821bd73120c04cf24c300414869d890b2aa89241a1a0b0d0bc08570c2c7e1ead4b008305c142e1e17048b8211c148e0d470ba385f5c3d4e1dd704338e9e46fba0c8ad124c20a4edbe52a30fbb82efc147e1faf0b6f8313c2b7e1d9d47c49f81c105e16992399b5244b05e56a341788567c3cbe7f3334ff8347c2bde17c5059a87b55e6e217750b6d8576c2e5616ab05f5878ec11761d7b0603856a43b5a5826c7c4ca3b475b29240dbc4c300418521f910428823dc14ba434f1f6085ec377130c010521856b4135a1e4d0b26827342b9a3da8d9c4c3004182e1e1704238351c3f0e1e270be487f243f422c4ccec4c290c2f861f4f3b6f85efb1b131f530bfd85cac3c7608bb11ee876b416061e310b8e7e62655ee1f52dcc4dec74869dd9898b2aa862333130c43053d825ec2e5616ab0ebd9ba1c180e16632e6a786263d7af208d0c4c2ef44d5656a323999a7fb7d13c9095a44bcdc5ed121efd4704b202450b9f689eb449231c3ea5d689c34487ff43f06087b0455859eb0d1376fb142e7ea26135e08df056f87b7c1a4a0a7d052e821342b5a0c17048b9f53c108e1747042f87e1c3cae0867064a82cd4495a16050bbaa2c843daa0a9eda44c20a4151609937044822d4196a084b0f43826ac1836f870cc44c30a42d160cfd057e8553c3f520a4b0b5f829f4badde0898621b4c259e121f833413829ec555a16c30b9591cbd2e11cf09eb84881b411a6b2091f3375c261a069709862182a2c10967afb064385a1c3d0e0a63045585aac13560cbb05c382cec1836a470e984c20a418860a8b0514b94242e560a7b0bfd87e0c11a60a190b818212cf5f60c870b31822ac2f361744f284c310c15161d7b04438761c50ba16c3042587e0ccf8e2aace484c310c15160abd0f41bcdc54c128e0904c982e4c6b2e5adb0b95875ec110e1d870b6199f1c10958e098fa98301c732e16ab0fd6825ecca0da609845a832d45c4623dd0b958d65bb41308292099b3043d4130b030f0c6a82618021f8705639b56be41392096c886c826105217037c38648268d5638cd75a0688263f5a4d8ae104c32d4128982098f5a879e52ce1bc098b338799c108e0a470fc38795c174e781734ff6d027548228ecea04c7f14ad8d94099f4c87fe3c8130a8b0595832ac2e560aab053d85fec150e0843542887e0b9013172b053d998c3e0130c010ee889a3c16620d411dd48cce43ff1800984008310c2c1a1e0d059667fc7d0e217150aba821d42cea159505ca87a54192abd71042187e0c2dfa9bf104f18abdc11a59bf1f1f887e64135e1daf0f3782dbda3e217af0fde9363bc7e30c010614b97c42c8216690f34832dc2aee0bf768f885ddc3f7a5a5f221790f7c869e7f76f2f8c30a42d168ef10faa8235419aa098f0b5787d7c11be1fdf042f82a7d23e2d1f1e1b8a4bc323e30adf047987ef42b666e770f8587b5c108e1f870b738795d16421e14c778c5ac41a4ad8f14278babc50de209bf0b5fb8bc30de39cf17978b8bc42ade173f6e787abc6141e0b8f3923b6444109df2f18537824fc2d7e92f1ce78b73c3c5e30bbd13559e05d05e326ab2c1794f9ce36ddcf1ec889ed1b39e348c71d6e9f8cc603a08d30b95831ac2b360c3b14d7bec448f8ed910c278c28342b5e9371061f763c6185a16917bb8bc3c4167e08bf72387c3c741e21d5f0bcf90e3dc1e31fbd352f683c61852168b67b8833f415fa1fa9052587ef4cc625d6ee7b8ecdc43f7a582efbb8c3004185209410eb882dc414d21f4f064787c3c14861fbd0479b1e847bfe6a4122c383453e6e3d37104146cdc73c4271b6e9b8c28a5d1419371ec888234c918e7b46e1b8ff5c4910e7b46feb8c7f8d4121bd718621829ec3cf6097b0b9582aac2d560beb05cd878ec11761d7b0ec3828ec2bf60c07046987d4c13c6162378b885d0df6221e12f8b8c20041886f4710fcc8316414b20cb7050785abc2b5e0a6f0ab7822bc3e5e0945059787ad43cf216254b38e49c4f02e1f870b238211c3c8e1da70ef385c9c106e080514768e9e4181a0c350f32aa08324e3168b4930b05843b4e17a714768211c3c8e16e70beb82f9c74f2f7c17eb07d1c61886d9110b618298d48e1e4718fde99e3b48e308295c3882c0df0e3e8a10ad46e1c6123a67c710fd876b3d0e308010414ac84510a2955152d8830fc137e17af041f82ebc15be084f0b5f85ddd8ca2bcd1053d879ec1a4a172b055582fac3fb61e3b045d875ec3b0e09eb0f64af6c57aa215a90f50822843ad2a581058e87c7418ea1dad686882ef42ea609e358a86f6c61052bb41040c87c25f66217e9546885b342e3a175313fdb25443b59a5b1d0d887e64135e1daf0f3782dbce8a2bcd10f3d82aac13d61ec9676887ef42caa0c932abb686c619260801062185ac52662dcb1050687834121a157705c787d7c127e0d010440bf2c41a4a16916158829ec3cf6172b0555859ac117609eb048e82c743d920b0367889a93c2f8ae750e158d98c558220a3efe58c2094142608d2ee58ef34410020c43053d859ec3cf6172b045582aac2cd60beb04ad87f6c3c7608bb0ebd85f6c3e7609eb04e487b2536620c590b2c824043e020d430fa1823e4105216cd7d989a93c2b52) (ReplayFast.packedGroup 6 0xa1998479b8a64b05d81998b2a91e5da822aa415a8cb27241a2676830f2b8255c2aae084705238791c152e16d7053382c5c175ab2990b98822c419621db11dd485c145bb1b299861482ec478fee9c8f14cdda0cad061e570695b9a83f93316090ad9aca85d0c19c9986819e8c3d93315936c4c6b2662b261dfd268363266100208290ac8876443d619499841482a2c16aa17550547824a41716d9e0ec4cc2074bba598998f3eaca83d133085d10c66a266173a2dfae44cc30a41a4e3678f84cc56cc15660934e84cc3495d25190998f4a83254133ebf190b2f602661052ef1905456fc662b662e1d21c79f4dbde3315550eaa82d542eaa092905c588493ae33bb290f4e65c662b8e3d2905218571c178e17c704238791c2e8e17d70aeb902eb9633c319064562c6614861ff50efab4c6611160c8b0bb98b23b463308f30f0a70c661566e148c18cc20d588c1fd198616859557c32e119748ca94655c3216ef0f12ad46732320bbd239989aadfd91a51985e285f143f8a161f0b77970f532330bbd2b517a4662cc2fb11061d85cac17d6ce190abaa6444882de1198f9e87af4179eee1923cb91ee37c33169905e79105ddc331e7d7f906b867ec32ce198b3082ef5da91f619ef9082f3c2d321ebd05de89aacad4647333f998587c1a4a582f6a488317c2d3e0b35247185b6c3bb6172b04d5822ec2af628cf048e7f06618020a437b90a6d243f9217c9069382c9cbea21f8904238291c3d860d410ed38569df0330c211cd66e066110e172b0b6d9238c166a7f33048f620661a061f35247185b6c2e561fdb0f1d822ec3b0e1dad33e39a9dbbfd3afe90faf85cfdd8d1afe9dbf485abc2adeec68fbf4e44041801b7e98600830a42d16f2e904f1a6ba411aa0cd5063b85a3c3fbe17a97d7482b7c8d561fe30609875ec2ef61f7b047d85cac155616ab04d59d29c2b36165b0b6d8581c3d360a87052d87aac153e1ed57734b07a4184e16270f13a1da4108e1e4706a387e1c2d8e0bc70fd39fccc1762e1e98b0282e841561c1e9860087f242f921f71050487e2410920d41042f87e1c3e2a48e30423931dc166a3d810ec9834159421fae9860090d3c14badb28cd74d95ec124e174705eb9a97ce025f2e986008290c2d163a1119c28aab5fed2d36905e985f4c16960b4f0ee18792ccaf698a906138589c108e1e470ff382e5c14ae0bc713089205c11a692a105c087e242ff6b3a1049e85cac2e9a09030f1d822ec2f061dad31037fda6100208290ac88764417221791046985fec3ff6172b04559ebcc3b361d9305ea87a130ed30c270b138211c3c8e16e705e3b2a85e552085f050facda6166a48e2e9b4e8da42d1eec68f1b4df64c732da369861485a2d5652ec69046a8335411a6768320d385fec3ff60a9f0b95822ac3daa169b0f1d822ec110e1d9b0ed6bb9a512d2085f0424b5e8595418969840082a2c91c60b350f9a83414143e084b2363b5024176216d90be8ab1a3dcd30c01052887b45b4d20d411e5087e1c10920847042f8f60491c61d59059a8b6b3b4d308010545824843f121d810be485b64184e098506428211c3b260d050b738212c196acaa124718217bd8d3bb4932bd6b1a63b0208cd058e631a768d21edf7fa46d1a770d2085d423482bbc3ba2d4110438611a6710272fb32bd6e1a745520c293b41bfd242f520aef0ee8b76a5a8221f870623b4ea41761a069861485a2c3efa08fd067e82bf418fe1fa9051785afc2f32a4610edf879558952095f5cd482fbc124a1dd15154a76a410bad4113b4182ec5bb521f870623b4ea6108e0a4706138769c3d8e17c92e1e87e241561dda9d954830033b530c0104388571c3b8e0bc704238291c3c8e1f870f8b8589c2fda17c90ea69d3ab73533a1119c2aa6a4117a92a0d4d4c200418860a8b5154a32a4ed060b350f9a9869c11a617fb0ffd8201c2e5608ab055585a6c3c7608bb0ebd8221c3b3617db051d834143b5a084b6a0485b643db21d810fc685b0c159a7c9d0f967caa610ba3e8cd954ffb243f4e0d470f13bb2a345530c010f2b82d5c108e1747061382d1dd9531fc90be482824e9d58ca9e2548257c91c61d9f30d3858244ea27682e254c23cc109217c9049e8a2bc184d98a98616aaca3d15308297f94856a39153092564e4622a6124a09d1043882f1c3c8e16270fe485f243f12e348ff94c234c116a17fb0bba85cac17aa285d1ccb63ca61486d8a11d3c826b46a824a07044569ca618021f8705cb892741a81bb29934c8325bb6533da11fe089373d6530b890f1e6aca7534292a1057999933e6530c290ae382f1c108e1e4706938589c63b983298600b64a41a82d5290fc3674a618520c170f0b8211c1a8e0d270f138c773aa531e5514b2654a618020c270f138211c1a8e1f870f0b8e33bb2531f8966a4664a618babb88f494c92b43b4e17a70fd38211c3c8e0d47069382f1c3c4e2f40e094c290c2d160949495087cf43d7a0abd0b58b5b2574521fc30ea582d2c17ee09bf069285a441926a4614ec46e8a61852168b040e8aab548c2e1c9611487df43dee0b3f0b2a9cddc885e9888e114f8f24109e0c3f0bbb82b7c197e479733cb859541a4ac3817de487c4ced061e570aab8211c3c8e15c70b8b8235c2e4e0b170bd6b40a413de1dd1280389a3ba0530c010414830a415160b530f82881b42b52aec905f485e0cb5b615690b7e87a2c11961d930ae88294d1b120bb1788087fb3f793666f6cc4a0bc4ad4647336a48827bcfe66099f048f87b54166a2b84f1e4fe7242cee098f046f87b7c2caa0c93069285a44869e0c17048b8211c2e8e1f870f2b8219dfd927f3358e482bbbf39316550649be944885ef548f4e4c55a41106bc80e4e4c30a410e29e011c7d6c726143e08d334a9bea23c39317af3a288324c1a4aa148ff64c30041486160530ff87813dd930c930bbb6bb2610520b036b64856a3ed93084f0649b9b23ad931d695cc0bcdc3cd930a7d7aa469b26d276c6c9863ea6d230d930c010fc38759c1a8209790ee27ab262cce1e6704238291c3cae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7704bb82bdc2bee1601058082cdc3caa1e7d564ca0fe5000aa405051d82aac3cf6080731fd82e0b480b08d3062185fec3ff6172b0455833ac12b61d7b0bed85b0c3f1a22c90596832b4136e15630b30a79e3000b0c43054585a4c19a61ffb04038301c11560aab0b55823ac3b361e5b0435828ec12f615f10f4282e0c2d6e0acb59fc832b419460a653b1d876db67f3166104f0aa5e43b6e16090ad9aa7e307f30c4304c1a27e42d260cd30ffd8201ca3da08ab0555820cc3c661f2304518766c14761db76a04832b42c1216b70b30aa7e63f929899418c627e611a6f1f9862185fec2e5608bb0ebda87e740b216c2e0fcffbe4555a346cff7ce4a841002082904c8856443b220b910bc8824dc116e0c7704bb82bdc2bee16010580878a42e521f77356d8310c1206fcf9053d825ec2e5616ab045d875ec180ea0594bd08334bf9f30c4305458210c3d960acb0ae58334c2ff61ffb04038301c140e172b045582aac2d5609ab0675822ec3af608eb0ecd8796c10d609eb051d8576c2ed61e850bbaa32642d6e0d350492a81642d86081d05deaede4166e15f10f2a85e65f9321db70532833650ef30ca304f0832b376f3168b05a9a95e42cc216555520ad0248f2e6d835a8cb50442c161e0b06899da0c3cae09570aab8211c148e1e470ed385b5c3c6e0837780487d2c3aa61e2ad2bcc310c195a09c90f648328c17e20989057285e9352f30cd90532725e6151608d30bfd8301c2e5616ab04438761c12f6084b5b3c829d539320a2acf3cc2cdc15121e550bcc955ec3fca17b6db3ce72643f05d6798599a59e63f4afc990b87699e61a4a08f9354b829544249ba79e3c882003b4f30c917bdc669e6151608430fc182b2c1056084af93cd70f4f63a1eace93cc2a2c3d163110f13cc200410520a710b3885b242fedbc798ffcb71e63b4e0ba704238291d91321e670b1ab568368f30c01061487e4410a20c510f5b856dc2d220bb10ae38771c108e0a470eb38795c3cce3e111b7f823d42dea16c50bfc8761300f349e705db8f84418721e57237d876135f730c8d059673ee6155608070ba97dee618020a43050683434161a170d0f868208c12ee1d8f0ad7822fc2f0215c30ecea5f64178a17c50fe282dd418ea1e750aba8787c3dde0a550bcc85ef418521683789cb34e53a52f32943ecbaae42c7e1dd1681c82ec42fa21f310ab48349c164e1f2704238291c2e8e0c270b8b87b5c2f2e1657061b85f243f923a795e9c85c2412060c3d054185c2c3f9609dd0ff682a4d357217835d5c85cac2ff61752dd5cc786c3c3223dccd5ccaa5c14f5eab9841482d4c2d061fad719c82945e672e1990be487f241a4e0b270f9385c243ee20847052385d1c2d2e15970bcb830dc103a165d0fd885f459e72b0b90bc1829ec2cf6172b045582fac3c36161b0f0ca2ce361730a8b0b4585bf43bfa15dd055987d2c3f962e23042587864190e08ab048d73ce610520a8b0b458240c1a060b030b1e875cc3e9608cb04258221c3d0e172b04d58286c18368b39c99c856a3e6730c273d5d8211d6071933985fe85ba3c6730c2905d8832c43e622e4d14fb6f4e62d16163d602c875cc10a61f4ae69cc58d413a2e53947ec82d4c2d06c538f29cc324ddc721eace29cc20243f920c270b138211c3c8e0d2705e38265d68222ef6f89cc278cd7760a5f711c875a42c6a09d1771c87ab4187e8fd94d1c858fbdc730c170b0b8245c108e1e470ba38349c2fae0bc705f38219c78fe3a790b0282b1418199a3984148778c8d563b070bbd82aac758e1feb0b7e8ceb3c4739d290f56830fc8d561d7b05bd85cac1156165b0aad9737579b21e9f04238309c3b4e1ed70be487f242c0a1e050b8487dc419721d590ff2829942f6608330f856c0e61a4eb7d8e81cc5a2de552085d4bcc8571c3b8ef3290f298211c148e17d70f8baef639fb3595370cc63f6610120c036a646df6618525407722c65f6615e61e55063e85e65f7b187d9864987ab3f7b31d9d4dec6ef663e9616030bf666f661886d35904f19aeec14bee0d96a6cb37643f5a795b32838588c14f633230b958340c3e6a1d7b0ec39ff1b9bb308290545858fd97420c3f2355875ec2ef6172b0555973742cb616db053d87fac150e1e9f0f8a8349515b21783068182c0c109615a90465857543ad217755e6c82cd4108e1e1f061385a9c3b4e1fc970cc892b43ee21f270eac822e414ca17470ee8820cc186e3a792b4562b662dfad4c90404af364108e16a70ed3892b411721f051e976f3661852168b069385f5dc8b2156970cc8320c6d1e475cea6cc5a2d97420c3f2355875ec2e560a7b46cc8349c164e1f2704238291c2e8e1ed70bcb830ddb3327784f06cc29d43aea246d0bf587fac11560aab0aad85dec8d560c3f069287ab4182e1e17048b8211c1a8e17470beb8789c3bae08671d3c85f241116160545acc5c242f660cb90ff274d679b32163f1afd8200410520c4363cc8aab4742208d30bfd87fec100e0c07715085cac11560aab0b55878ec11761d7b0443876ac2c3617bb0aed876b42b7aea590b7e87a0da9921f710b0487a7dacb27af371b49584c19d21f4d051682a843c5a16c30ec0857641781d659854587a2c3d9615cb11eea36243c3e557b052f87c54e9b9ea59854582d4c2f0657fd04818340c3ad2c4a90425bcca4119617d50692be165c8b2084706138235c3f92e199052987dc580b20a510b747916618520d2705cbbaca42ad1f859862187744176217d1502c85b0c2d2651ed0419878cc3d3e1609041aa332340b31f4d058e701662d160d27059387c9c108e0a470ba385c5c2f2e0c370ff6858f410064060cbccc32c410bad719744c71e66555a9b9904fe8210c117aab28cdccc2a2cb462221104148310c17d61fdb0f1d822ec3b0e1dad56cc8340cd4ee1783048e857f43cc6363cd6ccc22f4910dcd998fd69741b1b33168b70cc8309c144e0847052382e5c2fae1d9774cc87d2db3331f030eb9858f3d3330c290559857742dfa0a030bc1855a41206eb28f0ccca1841851) (ReplayFast.packedGroup 6 0xb310f98855a42c6a8765edb2828e448d2daa4edb2fab2532cad5a0f5b2c30041852bea51a03a459413220937045b831dc12ee0af70afb826dc2d6e1f770b2aad02554821dd166d29e05da8220bb1059887cc41a821569051c858d5d5921d854cb2c3314118a1ff90bd39b31c3c8e092b05f397feb22cb0c29040ebce9510ca09490f2aa599412d2167704c7826bc11be1fdf0f6f85e6418fab868cb32c5e6418020c29453287904128215710eb8829a43e9e15c905deaed2314cb0c010614a209504ca0a410f3482fdcd18e92c8c132c30041486ac650f2c825643cdeed24d632c5a2d30ca1d4b0bdf87fbc3e3e0bbd0ee8b932410120a097994a0ca416620bb0cc32c2ef5fe920bef711282c7b10cb0a8b7152a6e94145e17cf0f1782b3c199e082f0bfb87fdc2e6e16555520b5045c542268f0be8b1e942e560a7b042187b2c2ea5c7a58621878ec11761d7b0ed6a87e3374b0801041482a2d0b4a99a579e27ce962cc2e3a50648a16943b9de3a58648ac6950b4a0a2f0be78333c3fee173776d2c59555b4b781766d2c7e1c2c8e0b4704238791c2e8e1ed7041b82d5d234985a58400820a415169ff14cd2c29c42ce2e27935e5827ac3d96cfb8d8d2c2d3d3fe21e2ec8d2dda0c177a38aad0d2c31f48e45c1a58595bad053fe1fea58658b3a937d4bb3c50fd6a8095e64a92a5615273a961852d4115a0882ec42ad216d10edab6a943b4e6cc704238794d0d91daa58600970f4ed060d130f8982d5d2812174704bc9619b254b0c777152c5a3d178a1dcee152fe294132208b704bbb729615ee15f70b5bab2962caaaa415a0482ef4cf2ed4114a52c2d4c2d060bbd2951b6c956a31f8a58400820a41516bf250b8082ca5c4f217f729e385bac2e56166b045d8221c3b0e093113fd8212b7e4b0b530b41a2f14145e17cf0b9b878bc159e0bbd066785955548267972951ad0256a32d4116d92e0665915276830b2e8795c108e1696f992c3004148609490f2ab78943cb20959055b826bc3cde17990648bb4963ff20bbd6692c769c3f4e084706a38349c3c4ee198f292c30043c9e0b4f06878783d0222693b6a089da0c1a261f130f2b82d5c108e17470fa38229c3b4e169705a3aa84461869408ef12f98942cee08df0fef82bbc143ef625863e85e641922e224cb12d0b8d4d91e6258bcca20941922ea24c312c5cac15561d7b051db6c142d85ea258614ac094103afc25063f82fbc163e0c7d7112e8aa4ed06c225eed48f1c4b879fc25863ebd094c2f62c490ff785dbced0626ab3f997d09618520b530b41831f54d921f1f32bd8589cf5761e470ed49156d1151e825857b857dd4d9216b6c412c75dc167eda78d812c79a417eee2c9063ea8b23404b0c0106148790412820c710ab8875c4126e1f4f048782c3c2caacbc5064885e642b920c270f138211c1a8e1e570fd39da0c495a1639296872f163fee8bc5cff8bcf17c812eb40d9e2c2a2dab8a9dc50bfd8301c2e5616ab0443825ecb4ee084acee2eb714840e1752d6e2fd7142e561dfb693c7d7163b0eb5c58681828abab8b0a8b4ce285d4c2f26420705fd820ac1156167b0fc166716151617fb060385cac2d56088704bd8212c10561f82f0e2c20041052d7850bd9ac314190209910ac88764417221791049b822dc18ee0977057b857dc2c020b010f14a27e4151688c57a6287a2c11961693066987fec180e08ab0b558561c12f6f2854bc2b07e4113216990f4c82cdc3caa1e7d41fca0013e98b08d3054585fec3ff60c070b95822ac2d560887043d825ec1096082b05c1b9e143ff988c58f4982a34ea0db0c58400820a56f0a0c710538859c43ce20d37060785a3c3b1e1e4f05a7878042e0216290594a1114113216990f4c829d412ea17f70f2abb915aa8ae3450fd68ea1c3d2617fb0b9582fac103a7a5af1a2c234c151617fb0ffd8301c2e5608ab0b558221c10f6097b0425820ace1f60b82eaa2c310cc00e08d30bfd87fede28a172b0455875ec2fb616c30f3182cb412ba1f8cf8a2c310c2ff61ffb0b95822ac3af61e5b0f0385b0c3cc6afb905deb59e3dc8b0c43054587a2cc00e08d30bfd87fec100e0c070b95822ac155616ab04ad875ec120e0a6b0ecd87cec10d6097b7e228564d7e0a16c30f31822b411f209e0fe22c3345288a16930f3ebd1143c1e09250648bfd23e88b0c4304c287d650ef19445862185b0c12c615e50b396111611a60a8b0bfd87fec100e0c070b95822ac155616ab04438796c13d6097b4d3cb89e43f061e5504158212de50a1fa50f3e85c3c2b669aa13b1d6de165bf692a0ebc2c2575bb09978584fe90b1bcf0b0a8b0bfd85cacf5e61e8b04febca142c66169328f66ae1618020a43058685c343e1a1d77059f822fc2f0215c34bec85f3bfb0b15c9063eaed23bb0b0801041482a2d92f21e8b0465bd81418e20a710b38879c411520d37060785a3c3b1e1e4f05a7878042e02600765828334c2ff61ffb04038301c2e5608ab055585aac12b61d7b0b7d8796c3c0e086b04f5825ed9e0a0a237942a221415961fa50b8783155150a1f83044c85a64177afc990bfb62a1612069284f942c2a2c12ea15cb042164a16151688850b7e82b2c13061fa5713c85c3c3caa1e7d0b04856cd090a0cad044687f742b2e08473b1d8349cb2a584858b309cf9c14865683061185dcc16c645c77e4c62216108651ed0b4c829d43c6617f705f285c3c3caa989904476fc163bfa0a8d05c185db4183a0b2ce782c310c2d86f3050efe8210c2d321e9904ba947b411660ba54d82b6c163e9a08accd82c278415f21f4d0eb172c162d2615937982c310c1516e505155687e0c10861ecb066985fec3ff6172b0455878ec11761d7b0bed876b42d861f8d4702a8163ca0b08990b4c825d42fee1e550f3ea841411a60a8b0ffd8301c115616ab0f2d825ec17060acb4b3c6841611a617fb0ffd85cac11561e3b0bed876b43f1af1f94702c78741659f605e0fc8226419320a990b4c87a6414ea09753dfd8200410520a8b04c8856443b220b910bc8824dc116e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17350425856a411961d69784c95a0bb96ba1990f3c823cc2b666e32e65ac5a2d716a15b3055987b3c3e4a1f4b247182ed4139e1e79518c6e2d61516170b2b4185ecc1196b5c50425622d7966ae0b519c2881b56e6ab954f05ac778c3fc646ab0ebd85dec2e560aab0b6d87eec14f617fb0ff5bbd556e6b1f3d7e1a891b5dc3252a32399b52453232582f0f679fccc139eb3690b6772cd7dc321fcec59ac5e743bc61fe323559ebec3af61d931c2670cd7f0320d40c19ac20043b020b2b0b9587eac2dd6598ad69ac5a9c3b4e16050502878941171d5358f9e8d6ab2a6b0c17048b8211c2e8e1f870f2b8219d3821d93585e3bdfa3326b0c93611a7a4d614861da70fd38211c1a8e1e570eeb8308c3d66c6a0d09ac30041486ee350f02858142c7235651dd47b8d63b4e52510423bd0d31c6b17d70eeb87d2c1566c6a0cb1ac29ec2e560beb0ebd8221c3b0e0829062182a2dc46a084b5904bcdc42b52d0350b618588ccdd9e2358ac9820754411c235de1aa08d63f7a9034fe1afb8642fedbc358fde99adbb86b1da70fd38211c1a8e1e570eeb9581be86b1f870f2bbfb245d022a9cf21ac305c122e08470ba387e1c3cae08673f99660d6184e1e2704238351c3f0e1e570fd39fccba06b0ab533e3640d61a4af21177ea680d6182e1e1704238351c2fae1dd71d3cb2c63dfab0c010521a64648e6697d50b028793506a197d586008290d323247330f028581597421dcd06308f3cbd7ab0a8b28998564c4df6084b068199f1ba7ab08290545825542aaa1d550baa829dc151e0aaf0f5782d7c3bbe0bdf0ece85955b3aa09e306498337d72aa1f3d0f5e8573c85c66e42eceaedb5419bed1d50f9e87af44d5615cf23dcbb863a3abb9550ef187f8c8d561d7b05bd823ec2e5608ab04d585b6c3e36179b0f55b3353edab16bd566a6db561a4a1fbd13559b0cd29321f9f7630bd0442b9e16990bba85b6c3db6172b04558766d323247335a8c878142c0a7f3306778756419720c1f05428264de4c1acd58609ae55399abd8d50f4cb1484da6e0d250ae7831f4f92e26ab4a4c9db9cc2f6fc18ec6ac349541aa6a972b0b85dd4192a1e950fcf8327d041233c5060f68357293280990fcf822642f321775064a8573bdeab082941aa832641532169961aaaad542b520c71069b8303c2d1e1e4f05a785fdc2caa0c91770c6ad5613220937045b831dc15ee15f737ee82cdce42eee18e1aae755410518355842187e0d5aaa09fd7aaa6755612ee1d8f0ad46b5565306b5550bfebd5561a067afadaaac2a2d5a921ffccaaac5e3dab29e5558b9b85e641a4a0c9151648980372ab08010414b82542e2a15750eba821d42cea825504c8856443b220b910bc885aa43d520937045b831dc12ee0af70afb878a5db4a89f94462a8954555a0843046985fec3ff6172b045582e6c3b36087b0ffe85a4c3d0a16b70492ad024168adf64d12acaab5cf0a08d2c12ac20041052af950638829c42ce20d37060785a3c3b1e1e4f05a7aa1542fee0c950f4a8223c2e1efb490b30a61562b660bbd50cc6a1561922ee190f3e9da0ca5461e570aab8211c3c8e0c270b939654cec76a5210b8787c54111daf95841482a2d0b2afb9505be85df47ac28411053d85cac1176eba0fdcac20a4151695950b30a4a8412aa0b550baa829dc3d1e1eaf0baf8277c17be092905c5823e59b2a0c950fcf8349550229498e6cac573d6b2a3a1162906d6562f32a678eacae20942f9d959586218234c2ff68625040361657e32a08d3040085fec100e172b055582cac14768d14f8cac5985c32a09550aefa4a83c32b08290545b8a5413260cd30bfd8301c2e5616ab0595825ec11f2eb411eb0b2a5525420b550baa829dc3d1e1eaf04ef82f7c12520b8b0692af183952b0c010521834341046178f0bafaae13c52b0c010521ab2541a1a08230bc785d7c1a7ec12955c26b25611a617fb060385cac2d560b2b04bd823e47ac292a1053b87a3c3d5e09df041482a2c16aa175505ef824a417160cef0f12af183c12b0829054582bcd2a2a157d0ebe82df42efa0cf70b7b8593c129e166f0aef834fc3f7e0d290f9482e0c14f61e7b04bd85cac155616ab059582fac11761d7b051d8301c11a60bc50fe2888042caab4096a8ab34542cc2eb415364830bb9a2b0801468ac22b4195a1e8d55d07545737420c42ca8ac20a41516821504aa855543aaa0b550baa821dc14ee0a8f0f4787abc2ebe09df05ef824a41716ee150fe2a98542b9e2b85044c87a654cf1ee158677ac8554c2a15cf0f2a831f43c4a693b2ca9a58934c2b16990bba85b6c13b6172b055582cac13d60a3b75a08272574f21ec8d90ac2f14104a0c250b2aad0255b4a8098c10ac310dc38a0bc50be287f14184a0b75063abad942c86c815063b859dc2d1e098f04d78237c3fbe0aef050f85955ec4a8de50ee772057a7ca09490f2aabf95a02b0c0105218796412b21559055b8583c3cde0d2f0b978324578f1afe58600830a41922179975f2a209567cac7e504c8ba0938fcb20870600830a4192217994532baf96128215710eb8829a43e9efd84d9f2c34ddca49d3e5f6f2b7795fbca8de50be787fddebc9fde5849b825ddebc9dde586388763debc9ede5845b8303c199e8de5d4f2a3393ebcb89e50fd6a1794145e1e2f056785cdd594985e5e4f2aa795c4f209eb05558201c780da9e5e404b069393cb09916e52627962caaeae550f2878bc159e17376f7268797ddca8ce504c8857dc2d6edee5da04ab69515c9eee58621834dc169e1e0f713cad02413d615eb457282aac2d5616610403858ec195a17230ba97ab9615ee1e4f4672828bb15cb0c294172878bc2d9e0acf0417aa905a822a4e4c172f73942bee0b4f467277397beca8ce50f07aa905a822d4e4c672f8a85f1ca16930ba97539618520d0f0627a93964d1ec4e5d07287cc4fff5f8e58545b06942e5616eb0fdd829ec10861f83176e8340c3ffa084b136eb104341cb0c01061482cc43e6287650ab477d9618020c2904db85adc3eee1dd15520b50441762) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6c8f4e6c553d2219a9cd8600830a43f2208510628859a43cd20bf70b9b856dc3d6e86cd0bbbad1e413ea0bf5403c8324c6dfe17b1052e823dd35ea1fb7053ea6434cf7186cdf0c4b4b33f59b16616166aab35e59a9ff10b9b6ab362f9e2dab6c88b4b33e59b9ff149666cb36137efa4ce966c30b572a992cd8f1787fdc145ee78ce166e7fc43b9d82cd84a4b2d34185ab9550ef18278c3caa208743a6b5334192294ccea66c237d2aa994cd8600830a42d16bf4d67a687d5415aa098f0bd482bbc143e33cf0f6f8c2bc751e5cc71bc382cc43b4e5ce10423828e4bff9bf4d852185a2c17a61f4f063e895fb9e9b0c01061485e6530ca15710eb8829a418fa9f210ae461d361802164105fb856dc3d6e0c911b7fb8b23969b0c011b51a8d342c820bf70bbb85e6568f1a34d857987955aa9a8d4d56a6a1934137e0c9358266b536167eda4d061f6353618520a696d268213baa9b098f046f87f7c18020c29052185a2c16a60af30f2aa19343eaa0ad50b2582b7c15de0a1f04be8324c2f32f4c92e1e8cf3d781298350fe48769c174e0b3104238291c84221f87066b87b0c1a820c5318b661937749afa4d8b5fb9e33749b9a4d6d26c324d48999a4db9bba4433d49b0c01061485a2c3eaa0ad504c78237c3fbe0adf05778287c14aa17994c1a970f43b4e08470fc38cf3c12fa0b310fe4835042f820c212e70691363caab04d4aaa830041852e78d0ab8875c4109e179904beaed242b91b04d852185a2c2f860bd30fa7826fc12fa257effc6c79552f1ac78d04df825f419261f0b4d5082f5c2e8e092732bd65e378f1a6466f3c6c23e5471a878ce3c6c30b52f69878d857985955d71a0c935e1ab0633d71b08010621a5dd43c1a090d041fb8e34c00e8008f1c6c278dfa31a38d85e285f143f8a15750579859555b4ac18d44c6b9635c12a1de304f1b8624410ec58cf2c6c27bd631a091ee2c6fe6342f329864fcc6c2b3c2d9e082f6a088ea3d6812818d1347626362dde161f58c6ea9056812918dea08b8637fd4a818d784670636185a850cc0c6f13941851fe8d84008310c3f3208590b2c832dc101e0a0f0b57856bdad1b0a6f0ab7a4a343e7aea8d057985955ca1a1ebd68508233bd51bd28d046787af42caa0baf29519b0cba51b0a5550d264a37db4a0af30b2ab9434185aa48d7f868233d991a17f5063e935eb991b0c7d4646ecdd5e91bc6c9063e985ed26ea768360b06923618520bc50be287f14165e092f6a08aa9056812fea56272bc23616a616830fd882ec44d1e16d10b2e9b985b549ff0d8692b3c343d2a0c950f97a6154115dcf0d85de94a8de61a950d6a4887cbd6a32582f2b5191ccc125e08af3f99ba3d4165e172b059a85b6c91c5f30d841482a2c1452d50d0f97833c413aa0ba50b2d8796c2e5608ab0f6d859ec2eea1f830421830ac47b9d50dea48a543613c692a0f286e1434175da50da2839654cc4f5850d847c859541926910d411a664362d161da70fd38f7fdd26a084706a3855cd1c69910d861485a2c2afa1f7d047e833f415fa0af70f27829bc13be093f043f87ea414961fbd5a06828bc2d321d9d4306c2075c41a98890fd683495841aaa0dd104939942b261e93053d90d442e56b0f4f106f04a4178ac20d8be287f14163e0bef2e1e82e9c148e1d9711578a0bc2c9a5c90da06c2525b7eacff505e285f143f8a0b1f05f7a60d4b87abc090bcc85f243f921da70fd38211c1a8e1dd706008290c455e1f8953948a0bc775217c105109ca45e4f1cff5fbfa82e753111f7f5cc44834942f321fad040e9774c17260bef4efa877354269dbf5864c82a6414ea0b75123682fac2fd60c1b0b95822ac135617fb05c387a1cbade0b9d6efafaf5551319df5fafa8211d4e521e4d4f7a87ab3ebeb0a4306138769c182e1ead0b268793593ea0c2360faab4d42c0a16090bfa87f2393eb0c0104ab82d5c148e17470bcb82d1ce9d61e3ce0fac30041486177905718ceac1a819ef5860b8285c108e0a4753948765c14121ddceb7ac7ad4cf721e790ed38a89c2c2986f5861c820d42aca47790f0266bd715ea66310f3db3b445a398af58400820a4cc620a7b0b3d879ec2e5608ab055582cac17d61e1b0b0d827adc9ea08890aa482c842b52833505a8a4ce3c9eb0801041485b243e820cf10ec0856a41a42ea08f47ac2fac12b6488ae47ac24a41716b594f87afdee42f9db0f58414b4dc410520a8b05f58221c3b0e285d0ad4b40d410959f758fc38591c108e1e47061385c9cb2a6657aebbac5e75eda99775e1ba8598576ea179d4bdabedd63e7a6796ddbac7e3dd6ea1d9d55ba7add62d3236a2d5bae86943f9ec12904f1ae44366eb595350509db9b26eb617b3b4189aadf831c375d73a85a64177a1d9d773a87e3c1a4ac12904f194a8d2132957550c4827bb2aebd1750545999bda92247334c8c8267cfe66b819440c8247c10960b350ec999ce491c5d17585c9b52448e66991979b88267cfe661ed5048f99ce5b411ee758f5ea5ed35ceb0d2577daa19d31ceb0c010614a9a843ba2268f7264855a41412f600c33ac767550eab7b5443abfd243f9e0acf6a08aa9056812268f0be8b7ed413c67683068994a8c3cae08470ed3bc0242d9e08d30bfd85cac2e36169b05cd878ec117609050ed682c7540b20d4505a282334166a1678d43ac7eb56f6a8875efda9da0c3cae155704238791c2b8e17271476a6d25294a0aceefdafb8656a320acef7dac7c15e76a1fad05cebded617266bd6dbdac7cf4fe8e97b5dcaa8278c3bc61fe32355875ec2ef6172b055587eec14f617fb0ff5bbd53e76b1d9d445a8278c670a206d046985fec3ff6172b04558221c3b0e158778da9da0c3cae09570aab8755c108e0a470f238351c13ce1de70f6b87b9c2e4e083704738a3b474f2d1b4f8dac7e3c48daab28e8dac2a2c2d16b9550f9e822f5369217f7360bbaad42d9ea6b55c5a820cc15661f4b0fe58212c3b268d8946a469ad618520875059aba2a4139e1d696880855a3d56b08290545b32d41a6a0c0d6e5a8273c3e6a) (ReplayFast.packedGroup 6 0xbd305fb85a442caa0c9312bf71e7618020c290579859541926d53560c6821443d6e4ce14c86abeb4ee0dd39d8f9bbfa33273bbd9d04c8824dc12ee839d8afbb567416edbd9d847ca9c75cb3a922d0638834dc3b1e0b4f0fc7b56762d220af360c679677eeda8e9d4cce834dc2caa0af30b48bb1b3333b899d06388793c169ecf6cc4cee74b525420af30b2a8324dfd3a154f063f85a453499fe9d8b48a45b43e9e1fbd7aa4a80d4869e9c6cc74ec5ddc3f1ec3ccdb4ec30b5b539d69d8b4c82dd4166e17cf04678573c185e0ccf4cf676a77c53ab29d494eaaa763f3208b70f57876bd8e39b29d8f5e8333d253b08f97e4e78a7618de1e3f398bb4fb4185dfc9d8692aac75513a0877053b82a3c3d1e0aaf05af85d7c13be0bdf0ae7b4f55a59a16550fe2a482419ded61d5a0489ae3513b08014b8e82a042d020991049b825dc15ee15f76966b1e342caa09e30be287f14136e16b75520ad025ae3a16616b0e75c768d8ee18ccb8effa358e3aa71d8506b94738e3bd2cd63c68778c3fc61575491694f1c2fedab1d8f9e87af4166e17370f1785f3c119e0bcf0ae787fdc145e165561c0a5dd4cf2e17c50fe285b3c159eaa416a08a06344d1e94a4f28ec55dc2b1e0b8f049f85cfd471ac3ecec8efbfb42f3afe1d6b0e87e64116e0c0f0f57876bc2cde1d6f4916832443d7a0cceff0ec255418ee168f0b5787d7c2bbe17df4916832443d7a1dceeb0ec20441a220c915e0eae8743e7e087f6a0e6e877a43a0a0d04bb8763c2b5e175f069f85f3c3d7aaacce90ef50742afa0af70f27829bc13be9fed05176f07613220d37065b829dc2aee16f70efb85cdc3d7a922cea0ef8075303a0c71049b8283c3d1e094f0ba7a7fb43fed981d8600835043f0e0b47042385d1c3dae0b5705dea1d23c03b0ad30afb82d3c2ade0bdf0fdf878bd3fdb1ebd79667bfb7d022afed8b488b6ac5f66745105bb82afc15be177704df8337c2d7e1f8f05d787675f6eac3ccf5f6eed24fda1abed86388763d831a1f8ef9f6e143567db16bf49f674fb63d7ad2ccc9f6e64d52ee9e3ed8b5f9519d3499c3eddef68767533dae78cdef6c7cf5abda0bcf04de87af4107e165529519b0cd8319d5ed852a82bcd0bda083f0f48b06330bdbe1193b41a869566ea617accf6c226419320a990b4c829d5bdda157705c787d7c127e173f05e783245fddb1e555f76c3495e919deed847ca9bb418e20d370b478793c169e17f7052a83245326aae74d376c91b417d617eb0ff58306c2e5608ab0555826ac2ff60b870bbd87a1db9da1dcf052a8324411a609e32355baf54c64ddcedf27687bdc2a9e0c7f05178324415e6c18d0b5f91aac40d9e4edc7b6b7db46d460c01061482bcc3caae0ed4076855c43ae2084f0ae48324c1a4a097d4f90783b6137e0c936efa97f1b01dbbf6d77d685ddb7edbc18d4bba77db62e6e1ff70f1787f3d9edb16554c9a63db68d5608d2fbb6c28343aee1d8f0bc78237c167e08bf66b685a652aa9bb6d861f99b1c192687d93eb38305c3c2e091704238351c2e8e17d70f138775c10ce3a790fe48322c495a1f71041992ddb9adbf96d0f9ead5b3eadb0a91787a6d5b72ada09494aaa655b62f9ec12970c48278df4a20c3efcb6c2bcd92da16615566b1e343d220c3ee4b6c23e42caac78d48b6b04a52aa9916d84f1bf9b4167e08bf61a8830fbfcdb0c290b45b0f35f4da92cd04bea59b43efa08fd067e831fd9fe9966df3c6b99b61486168b0ee982f4dff19fa6d852185a2db8da850d0ee982f4c3a9617bf18038349414bae0f10f6b8575c108e1e470fc38349db269dc6d8fd6a71b6103aaa0cf636c3004185216410fc8821443cd20bf70bbbbbb253f5ac1290692b21b43f5a1dbd4b8c85ec418baaa0ce436c23dc14ba17b10ae382f1c108e1e470f2b85e9c2c2e16050fde9589c14859fad8b9bbbeb612fae554d7d6c78946f2dcfad8b3b8263c11be1fdf6bd6c23e42caac78d056f8324c2d2296ad609487ef5e35a1edf054590d3c182e1e17048bb90d4108e0d470ba38287c3f0e1e570eeb8219d935a0a9f06929f53cd3fe085f057782cd491c616db0eed85cac1356f3710abd87e0c1086285d0f65be623935b15b313b6a54d3e35b1fad70d6a64a52c6a4e64f0d6c305c122ee435042385d1c143e1f870f2b8219c1a4a69ff4b1a82bbc10861dfd5f4465ab63b9e097d559498c9c3f5aec994656b72b43d9a82ad040685fd5865a90ad0f02879342c9abb890ed38211df15982add154b4cb5995a87d8ee56d3995ef6a99890692ba933995b94ad0521632b6148617995154b7cb5295b164d06118218c86a21e936c4c7e2b618020a430fc38795c1a820c230fc485de42ee6aa09054e929d3215b0a43060b8785c108e0d470f2b8775da631df2dd154a9cb50fb21e17048bace241a8e17470eeb8219d16321604d396c300414860bcd0ee68308c1a721eb306a0a54a43f0e17c90423828f47a39d32d848bace242e8e0867050270cb6101a17f50f028219c6dbadc34ce96c5f3d2599ed2d86008290c3cb20959055b8583c135e1e6f05b7b48b58f1a17af0692af8b5825209e306028769c3f4e084706a385f5c3bae16551d3c87ef4b4020c8b22cf85a2b7c5b0ccf052a85e643ff21da70bd387e9c108e1e4706a38349c178e1e276d16821f45e81fa2d8649825f5a131da2d852e8317410de7c3d2732bb265ef6a9989680a748b78f1a7450c916c300414860bc50be287f14104a0c25063a879d42aeaa82d0f2c825642ab20ab70b07826bc3cde172f0697b71e5d05a74510648a1b34199de82d8b2a87fe3505b82cd7d66a00b4167e08bf0be7a1b3546a20c3ed016c29754c0216acc016c30a42d16a9cd79e687d5415aa098f0fef8773c15de0a1f436682b7c2caaa7cd86008324c679ebc092e1e82cc43b4e08470fc38350414722324f9e6c2bcd259a86cd61e6a4b342caa83cce1e6c213d659983cd852185a2c1926cdcd05e987d3c3f7a257ee6e6c30041852e9cd4286855c43ae20b71048782c3dadea86f5064787c3d35ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c9529087f243f12c334e501e300d8f198a038bccbe00c2afa0af70f27829bc13be093f6601823e5c7dad59d064885e7533dadbbce601c2dd5adf98c038f9ea72f3e80784036fb66d00e173e171f065c82cd43bca33d524716100e2f3ab69cfc01c32457dd9b8038506825dc3b1e15af0baf834fc3e7e08bf600185a6416ea17cf7ab6b0af38007d6fd0eceb35b3fffb0c01052187e643cb209590aac822dc156e0c0f0b0787abc3b5e1e6f7f7e830b42caad9fd0697878942d221ff90ed382e9c2f4e1fa76e3c8211c148e1e4706a385cbc1a4e1e6705e38789c51daac01043782e75da5a1f3d7cfeaf37523fa0c5d27329f0f507ba5dd2fcfec26f59fb20cceecfedd1441a4a1ff90ed38211c1a4e28ed0eceb07f523fb0af35e6ebe8b4199dc1fd852ebded410ddfefd8bd785e758f1ada9d0f9e859541a4a17990648b34943ff1d6fd86008290c178a17c50fe282094184a0c750f3a855d5d9fa1e5904ac85564156e160f0f3785cbc1a5edc794e7e85ebc2f3ada9d052ab405339fb169174167b3f618020c29487e8250418e20869049b8283c3d1e0b8f0fa7a63f42d2216550fdea72f331fb084f0bceb6a75245a0949052a832443e7adfdcc87ec20a41516db7d05aa85d5410ee0a77054782abc16be175f04ef82f7c12520b8b0677b567419be179d0b2aad025b53a0949533c76df7d6fa1d9d69ce7adf716fa1e770ecea937316fb0c010614a65f42c8209910fc8821443cd20d3705fb856dc3d6e165552bead1e42d2217990b9b82bcd79ba0c930acebf5434afb17770bceb6a75245a09490f9eb955332fbbe7d04bb82bdc2bee09b70b5bb56742caa0b770bcea4a755482b4090648a46337cfb9e7d6f3ec5985b2399e7d8579859541486168b553e85f0c17a60b4f6d3e826fc2f3a922d5e6e87cf5c47a257eed3ee3e7534fb1f3d0ecea48b354fb0c010521bfef41a1a0b0d0ec782cfc3ddee07d06168324d405a163f05cea48b579ba1f3d0be7a1f64fe3a1799060b8785c122ebb6d04238351c2e8e165b0beb8789c3bae08670b958e9e42f92160504ada2d641115e07d861f85e75253abcdd44127fef71f7a1e4f6c5eb06356c7a1f3d0bcea48b31f7bc18d63de87e3c3c1eb409729285e752539c7bdec5eb96343e7a179d7b1e76ef7857a92bd45de85ddc137eb3ecc5dec30a42f3aee757b1eaca743e7a08bd5ede879a417eee554dedee76f418fee0bccedec5e651b7ae0bd040ea46f31b7b0b530b4182075c17a1fef0692995ed3eea0c2705138589c108e0a470f238349c194e0bc704cbb27251cea165cc8dec30041486168b0ee982f4c2fa609c30ee18312c3c960d2532bda8aa4184e0a2704938211c148e17470ff382e5c14ae17e70ecb8315c17ae4817352f82e0413c658175230b7fa3257b0adf7e5e85e75dce9c2bd861f85e75eed9fcbd856f85e75aeeab7dcce5ec30a411f2d8bd0638831a4126e0a0f0f478253c15e6f8bd5e6e83495bfb9f8bd85ce85e75deb9d8bdf05e8255418ee168f0b5787d7c2bbe0af30eceaf3756fb9e0bd8579b06353e7a76836f9e85e756c79df3dfbeead8f33e7b16b15b1e85e756d3a09496b9e855f54a19d73d841482a2d967a15550eaa82d542eaa0877054782abc16be09df647a72cf7a73a933d0f3b824fdabdae51cc99ec34941852168b4646823f419fa0af70f2785e64c34ea2a962548257c3e2ae53d0be287f153479e53dd03491aac3af60b7b0bbd85cac11560aab0b6d85e6c3d360a87489ea32a43e6a8b34c89ec2a2d347a0bef048282cd5bb5217750fc385754108e084b0ed3a28458411f63dc916a5ed36c7b16bf728682ddc157e0cdf041f834952eea17c50fe2b9633347bc18d651e85afdcb19ca3ddb4ebdf75a142179905f7b0894163de23d852185a2d807a1dd305e985f4c3a960bf70fa78270c18961e2f0ff787c7d1f3a9aa1453287eb4caf60c2705138589c108e0a470f238349c118e0ca70bf38765c18ae0bc704cbaa844b02dc03d8614b7f75dfba1e6972aa77f7618520a6975f67bf77831a76837bee9cdddcb19f7ddc9eeada736fbb0c290b45825a43eaa08d50b3b8263c11be1fdf0bd48552c3b9e1e5559ae87cf5c7ba0c913b41a4f762f32a2a8f1eeedb743f5aa1dd7eee60f762b269988feeec32442f320d255154bded4148616830577b76a43f0e0c4704238291c184e1da70ef39860c2f2e16570fe4abeb42c0a0c0d050585b74184616e30b1e820741505a1dd85e285f143f8a0a1f0577832442f325c3d0ed38211c3f0e1e576ed46db763dbe82dd056fb2b74178a17c50fe28287c15de0c910bcc8cf3c1962b868e56ef3eb4117a0c910bcca8aa545ba0d256ff468b7615de0925463460b76185a1e9131936f376129208f97a6ea937559bb165577f682075c9b9f4dddb4e87af5553a1f5f59ae793761a4aa8dcd26ec28342aee0b8f0ed787d7c127e173f5ef6b947351bbd55d73aeb5d743e7ae1c977aebdd75825209e37faeade242eedff5d8b45b3d743a969d8904df7bd7618520a697b6473d77eebaf76d79f67dd762f8a1fc574ae75d77273a922d769679d761852167704c7826bc11be1fdf0bd482b7c3dbe0c93052eb4d743e7ab35dc916b3eb3a6bb0c0161d0bd574148a211d060b8245d215a08470ba3820342d8e086770f487ec3eabb0a1f721a90d3baabb1fad762e85f143f8a922d0f9ea8575d2ba16770fefb9973d2bb0a4368aeb79742f861fc347ce826fba2bb0c0105208590598b9a15d8600830a43c8209410634b3173bcbb0c290b45b997554ba1f7d047e833f43cde0b3f67ce85afbccbb0c290b4587d5415aa09af046f82b7c15dea7cd050f6a97618020a43612eb31743cb209590aac834bd78f2172ee12ec300414860d0d0586830fc1926cba0f62ef04a413c6aa0ce62ec30a41486985d053487d3c109e0b0f17d98243c192616554c8c91ccc6f21985dd82e85ddc137e16bf57f685955cb19b05d861485a2d1f3ac79d0fbe823f419fa1ef70f27828bc137a16910b2ab3e76e6ee860cc7cec290c2d16) (ReplayFast.packedGroup 4 0xcb7053b855dc2dee1df705fbb300daf0616910bbb85e7533da0c916d4e75e0e15e61d9d4cf6af3742e6e1e5577d6823e5b779db83d5c185e3c167eb802d5c1c310c15168283056987b4c2ba609f70ba7821fd9506ed83044c85a642c5e7a177f767b60e3b3a82a104f1ad60dab3a1ebedac1c30b42caa0d255d41baa0da306b51905de91ccd323217ef23cb960bca7ce16053f99ad00c2abdd1838521832543d2a82f10aaf82e7c11e6c16149308a3b43b4e17a724bb8211c3c8e090b04d985b9c3cae17d705f38308c16f2fd60dd41c58bcf42e17997a467aa0e2cc20bbd28ab72a0e178a17c50fe282dd42e3e17ef6aceb79f42caab18cc141f3c0c3b3ad69d4201bc20de906094f0fdfb5674157df483ea41824dd0739d4838579afc0d09060bdf6ace8337b090798835441b220c2d221f8ecc41c2d3d79ba1e2ed441eafb59107bcdd0517bd00be10708010621821642cb21f3704078283c155e0c6f6b466fc0e18e209370f478253d79ba1ff6e781c30041852c5030ab8875c414d20937050787a3c171e094f0fa7b300c2f32f5030ace82e742f3a0a4f042782a443caa097d0ae48309c3c4e092704238351c2e8e1e570beb8785c17ae8f28fa81e67b43caa0c915281b280c109da50384bea72f38a070a430b4582bcc3caa8a030ea5857dc169e156f05ef85cfc3f7e1dc3660185e643b3a99ed733687cf411f20c910600b6ef419266a5f0f6b8775c17ae084706a385d1c3f0e0d2704d387e9c124e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ebd04deab3732e87ee4304aa831dc2cee168f0b57826bc3ebe08df0aef85f7c3fbea34305bab79f43b9e0a554d3ea72f34687165577218255418ee168f0b57826bc3ebe15df0befa450d257aee4304aa831dc2cee168f04c785abc135e1f5f046f8577c2fbe1fdf0ece85a45397a1f3d0579b5eb32287ee4304aa831dc2d5e09af046f8577c2fbe1d9d4cf67b90e18020a43542187e643cb208b7055b8303c2c1e1eaf0ed7859bc3cde1d6f6601bfff411320c99054c85a6414ea246d066782fac2fd61feb060d85cac11560aab04d585fec170e177b0f43879541922a4430ace85e75f45a17aed221c234c13c646ab0bd798b1da1320a5d6efa821bb50870c010614b6e0c1882164104c8879a41a6e) (ReplayFast.packedGroup 1 0x77218255418ee168f0b57826bc3ebe15df0befa8d0c178a17c50fe282094184a0b75063a879d42aea974304a487675505a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 110, 113, 128, 145, 169, 193, 213, 215, 234, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h106, h110, h113, h128, h145, h169, h193, h213, h215, h234, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b64 b72 b84 b96 b106 b107 b117 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
