import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(61,true,true),(19,false,false),(54,true,true),(31,true,true),(59,false,true),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(61,true,false),(19,false,false),(54,true,true),(31,true,true),(59,false,true),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))) (.fork (leaf 113811198828687) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697059469)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801187861)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 88520954929301) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88253503491431971867082756))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57728185999397) (leaf 57728185999369))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 34637770743847) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 131403384938639)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 100617327796375) (.fork (leaf 135801968320663) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115943860034904130))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 1630279))) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57730333745221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887))) (.fork (leaf 61029271330831) (.fork (leaf 100948774286038799349235726) (leaf 114912858267791)))) (.fork (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 113813078204559))) (.fork (leaf 131405532684431) (.fork (leaf 139639123456720932223631502) (leaf 139639713815581685712470158))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 64327403610181) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 53332690018385) (.fork (leaf 53332555800657) (leaf 53332555800609))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 62129856700463))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727329300565) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 2023543))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 2039929))) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554745) (.fork (leaf 136905775456441) (leaf 141303956283625))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 17114816755)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 69827243532351) (leaf 140204578889967)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4227345))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4276501)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4276537) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4211027) (leaf 4227413))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4325721)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4325757))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4505991))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455))) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 112163608428616) (.fork (leaf 13422518344) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 1925235) (.fork (leaf 79187223900077411688054791) (leaf 40134926016521)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 81604190059559036492267526) (leaf 96217938911367))) (.fork (leaf 114909770817679) (.fork (leaf 114908697043081) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 48932092846089) (.fork (leaf 88520954929289) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 10537361555) (leaf 103914386186381)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 17044242358287) (leaf 105014032031895))) (.fork (leaf 122608365592731) (.fork (leaf 31338833158153) (leaf 57727112224777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 105015105904783)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 31339638464533) (leaf 33538661720085)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 103915996995733))) (.fork (leaf 1499191) (.fork (leaf 66524816023577) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 46734143692805) (leaf 97926681079912863791333380))) (.fork (leaf 48933166964745) (.fork (leaf 114912455614661) (leaf 138430640403999518730313922)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (leaf 59929625468997) (.fork (leaf 59929625468941) (leaf 61028197523471)))))) (.fork (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 102762974708232082422267924))) (.fork (leaf 134704470204565) (.fork (leaf 122609976631495) (leaf 135804653068487)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053652125) (leaf 64328745918563))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 69826572574823) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 69827109511223) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 4243717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260111)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4292895)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4309291) (leaf 4276531))) (.fork (leaf 4227385) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4276549) (.fork (leaf 4309323) (leaf 4276563))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4325725) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4456839)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4522395) (leaf 4522399))) (.fork (leaf 4489645) (.fork (leaf 4506031) (leaf 4440499))))) (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 4473319) (leaf 11677687854))) (.fork (leaf 942147) (.fork (leaf 37716295688) (leaf 37984780302)))) (.fork (.fork (leaf 38521847846) (.fork (leaf 38790381618) (leaf 38924746820))) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39730249820))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133034092) (leaf 40401535092)) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 42149421623) (.fork (leaf 5227125) (leaf 5309055))) (.fork (leaf 5390985) (.fork (leaf 5456447) (leaf 5472915))))) (.fork (.fork (.fork (leaf 5538459) (.fork (leaf 5554845) (leaf 5620291))) (.fork (leaf 46176444995) (.fork (leaf 46310679107) (leaf 5702319)))) (.fork (.fork (leaf 5718705) (.fork (leaf 47116083781) (leaf 47518786119))) (.fork (leaf 5800635) (.fork (leaf 47921488455) (leaf 48324190793)))))) (.fork (.fork (.fork (.fork (leaf 5931723) (.fork (leaf 5980881) (leaf 6013653))) (.fork (leaf 6062811) (.fork (leaf 6095583) (leaf 6144741)))) (.fork (.fork (leaf 6177513) (.fork (leaf 6226671) (leaf 51143107153))) (.fork (leaf 6259443) (.fork (leaf 6308601) (leaf 6324987))))) (.fork (.fork (.fork (leaf 6341373) (.fork (leaf 6390531) (leaf 6406917))) (.fork (leaf 6423303) (.fork (leaf 53156618839) (leaf 6488847)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6570777) (leaf 6587163))) (.fork (leaf 54633194075) (.fork (leaf 6595163) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 20 (by decide))⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scStep1C 6 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scStep1C 8 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scIncC 10 1 (by decide))⟩⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 2 (by decide)), (sz.scIncC 15 3 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 2 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 3 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x24e044e802743e381e3a071d86c702c74063a1d1c0d1dc0a38323a091d008e0f0ec1c380c3a1a1d050e010ef0e0e060e810741038003a1fed83fb01fb437da0bec03edc3bd81bda05ed0cf604f6c03d83dda0eed03760d76f82bb00bb439da0cec04ed0c76c11d801da1f6d07b603b6e1b6c0b6d01b6875b035b6056c196d04b6805b079b7839b019b434da0a6c026d0e36c18d808da086d00360fd6e0fac07ad0dd682eb00eb61dac0dad02d6866b026b7e01ac1ead075681ab06ab4155b01560e56832b40958115b802b07cb41e5a072c1b2d82cb00cb43a5a0d2c052de192c092d0096878b038b40c5b0d160516808b43858185b810b020b4005a1fcc0fcd81f306f34179a03cc1dcdf06e602e6867341398039a1ecd83b301b34359a0acc02cdc3998199a04cd0c660466c01983e9a0f4d03a60da6f05a601a6875341a980a9b0ca604a6805343c981c9b819306934149a024c1c4d831301134109a004c1f8dfc1f180f1a1b8d05c601c6876360d8c058d0cc68263006370f46074681a343518151b01460e46832340918111bc01183e1a0f0d03860d8682c36030c1d0d068681430643704860086878341c180c1b0d060506808343818181be040c080d000687fd03fd40feb0dfa05fa80fd43be81beb817d067d413ea01f41ef583bd01bd435ea0af402f5e1cf40cf5027a863d023d600f41f7507ba81dd06dd705ba01ba875d41ae80aeb0cba04ba805d43ce81cebf033a0d3a829d404e838ea0c75811d021d400ea1fb40fb5c0f68376a0bb501da0edac1b680b6a19b504da00daf0f5a075a81ad43568156a02b5872d032d4096a08b400b5c3e681e6a07350d9a059ac06683a6a0d35029a0c9af824d004d43c6a0e3406350d1ac1468046a1c35061a021ae083400350fea83f501f561bd40bd501ea87750375781750675413aa01d41ed583b501b5435aa0ad402d5c39a819aa04d50c6a046ac01a83eaa0f5503aa0daaff05aa01aa875541aa80aaa19558255005543caa0e540655c34a814aa02550e2a062ac08a810aa00550fca07caf03ca0dca82e5407283b2a0d95816506654132a01941e95c1d280d2a1a95054a014ac3928192a0495044a004af87c503c540e2a1b140b15018ac3a281a2a05150c8a048ae01141e15070a8185068560a1402150e0a8305010578205000543fca0fe407e586f902f9407ca1de40de5c0bc833ca09e500f20f72c1dc80dca1ae505720172fc39c819ca04e50c720472803961f640f6503b286d902d9701b20eb2835940ac832cb04b200b2879941cc80ccbc34c814ca02650e32063281196086400650fd283e901e970dd205d280e943b481b4b02d20cd28269403483d4be0ea406a50d5282a900a94394b065202528229401483e4b83c901c94364a0b2403258749034940a4a19240925e01241e2507128189068960a2402250e128309010970412001287f141f880f8b0de205e280f143b881b8bf817106714138a01c41ec50762c0d88358a0ac501620e62e0cc404c50c628231003161f440f4503a286d102d1780d1075141a8a0544194504a2c02883c8a0e4503220d22e0a4402450e22831101116084400450fc283e101e17c3708170a03850ec206c2816161984098500c287a103a1703420d4282a140508390b064202428221401083e0bc1e080e0a1b0505820182c3a081a0a05050c820482e01041e0507028181068160a0402050e02830101017e080400050ffc83fe01fe437f305fc01fc877e41bf00bf3867e027e403f21ef80ef981be06be415f202f81cf9e0cf804f90c7c823e003e43ef307bc03bc86de416f006f3875e035e40af219780979805e079e41cf206781a79f053c013c871e418f008f20879801e07ee41f7207b81bb9c177007721db906dc02dcc3370137201b90f5c075cf035c0d5c82ae405703973065c025c862e41170017387ce03ce40e721b380b3980ce074e41a7205381939ff049c009c878e41c700c721a39828e008e438720c380439c107000721fd907ec03ecc37b017b203d90eec06ecf02ec0cec8276403b03db20ed981b606b6415b202d81cd9c19b009b218d9046c006cc3eb01eb207590dac05acf80d6075641ab20558195904acc02b03cb20e59032c0d2ce0a5802590e2c831601166085800590fcc83e601e6786e602e6407321d980d99816606664133201981e99c1d300d321a99054c014cc393019320499044c004cfc3e301e3207190d8c058c80c661d180d19028c864602467008c0f0c838640c303433050c010c8706418300833c103000321fe907f403f486fa60be803e90ef4837a017a70cf404f4807a43dd01dd303740d7482ba405d039d3e0ce804e90c74823a003a43ed307b403b486da416d006d3875a035a40ad219680969805a079a41cd206681a69e0a6802690e34831a011a6086800690fd483ea01ea70dd405d480ea43b501b5302d40cd4826a403503d53f83aa01aa435520aa802a90e54c1950095208a900540f94e0f2807290d9482ca00ca61d280d290294864a024a7804a078a41c5206281a290514c045038520c2902140414e00281fc907e481f206f260bc803c90ee4837201727c3390139201c90f64076481b261ac80ac9016487320332702640c648232401903e9307a403a486d2416900693c3a901a9205490ca404a4c02903c920e4903240d24e0a4802490e24831201126084800490fc483e201e27e1b880b8901c48762036240b130cc404c4806243d101d1381a206a24151202881c89832201224111200881f09e0f0807090d8482c200c243a130684028486424121002138782038240c121a080a09808207024181204080809f00040ff883fc40fe037e20bf180fc077c41be205f019f1c13e003e21ef107780378c35e015e202f10e780678f02780c78823c401e03ee307b803b886dc416e006e3875c035c40ae219700971805c079c41ce206701a71fe0a7002710e38831c011c410e300380fd883ec40f60376382ec00ec43b620db005b1866c026c403621eb00eb1e06b01ab1055880ac072c4196302580458802c43e601e6381cc06cc4166203301d31834c014c4326209300131f0f180718818c4346014620231870c030c4086208300031c3fa01fa207d10de805e8c07a03ba20dd102e80ce8f04e800e887b441da00da30d68056880b4439a019a381340634411a200d01f5183d401d4436a20b500351f8754035440aa21950095100a8c3ca01ca206510d280528e02501c51062881140214600501f9107c881e406e4782e400e443b220d9005910cc8c132003221e9107480348e1a900a91014887240324604900891004887c403c47c0e2036220b1101880e88834460510191104888044078470708030886844142004230e0806088104410200023c3fc01fc207e10df005f0c07c03bc20de102f00cf0e09e001e10f7083b801b861ae00ae10170873803387f02700c708238401c03ec20f6181d806d8416c203601d61c1ac00ac2196104b000b0c3cc01cc206610d300530f01300e308318408c010c2006187e803e840f421ba00ba1c07403b420da102d00cd0c134003421ea107500350f86a802a8405421ca00ca10250c114001421f2107900390e1b200b21019087480348605201921049080480788783880188434420a200221870803084084208200021c3f801f8207c10de005e0c07803b820dc102e00ce0fc138003821ec10760036086b060ac002c10e608330013070c600460803043e801e8303a00da082d0406803a83c1a800a82194104a000a0879060e4006410d208290009070e20062081104108000830fc007c081e0437001703e03801d8106c0816006604130300c00f4083a040d00350382a000a0439020c8004818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27410bd6835b4187e220904af8bea448d20b250b9282e242ea63a6985948a9a63ff6160704dd829ec1a2e09171a48491a63cfa176b1c388262c16461f5b0afe4bea610021e7d0adc826e4575315fd05c088ea615b6084b0fc54b6a63d760bbb04dd85eec3ff61627060b85c5c1652097d1d48898442b660d43048e82d3279530b0b04094b2a61802086505328257c133e3b29046082eec585237298bdd85c5c4c213b2984448f0242e5133298400879f417020a8b0fc585a2c10960a4b065582b6c3fc215fd0bec827e24c5309491d14c5c24111231009914c341c18f63ff104604b0a617661ebb05dd8ea44137617bb04e98305c2e2e15f30529856ca779308a30afe4af26180208a9065c8b124729232c906a2825e4170e178704dd876ec3ff615bb048382ca47ee217289964c25f466c20c6f0f81859144312086505328257c133e23490ffd8581c13760a7b068b8245c47112349860082ca42e521ea5044489a427293314919b08d60262930c0106a2825e4170e178704dd876ec3ff615bb1124c5ca478930c8904604b1261802097d0f3082ca43ff6160704dd829ec16ce0d17048b87c0c4712338986a28988247130c6f0b228862414ca099f1ac0898441aa615b290c4c30043cfa097d14f88788c164608a30551857f42eb61f5b0b458262c2dd6176b049d8275410b2178f0bae8d7c464121e6106b082ca43ff60a070b03826ec10f60a7b05b38345c1a4e09170f8189844169a0d430ad94c82657e222099f988f0263ff6160704dd829ec1a2e0917130882f4c13653ff1845482ca42e520949058485ba257e3095f06bc82c94170e0b8912484d7c617c6091f043c8f04253e339d10bc7895c419f616fb04dd85eec3d761e0706038d3c245e30af904028b3c640220aaa9a78c5974180208a9059485ca43cc23f71846082c246ee30d490b7449dc63df22151057c4adc63cfa0b631f808c9843bb617d91470495c63f5a3cd11a1887be415f215d91bd888e4410020d6d061f8cd441942387105928257c10f226209c38c2dac2ed6168b04c58776c3eb621a09bd8c25f47a620d6d061f8dcc413de165d19b087c0c18022cb10460827d417c6091f1358832242e5126b18ffd8201c13761dbb0f03879ec78412cb18f5d856ec13761dbb0ffd85e1c1af23f318fa485974165137318f3e8fc042fb22b318eed8ccc62d16175b14e04f4c61152097106b88e6442f2215bb05dd876ec2f7617870683825e42e6216e90ae882744187e2c5104f74d0c63cfa0cab0b5585a2c1716175b0bed82c4c13c615fd0b318798c187e09ef1ee8c35b45ba31dd106b84d74612da08b104b84e7461002085904ea85bac13d6168b05c582a2c2d561ef91968c23843dc20b809e68c30043e420a6104b8835b4187e3351057c832ac2d56168b05c585d6c2fb621a099a8c20047ca221a10bad82b6c2d16084b065587e2c44a121518f6082e027ca308010eed85f6c2d160b8b054585aac44a30b810f6087be258a30b6318088fc0248a31f4905944e146111217290b908201c7f231dbb0f3d4be462d16165a9bc8c5a2c2f16175b0fed8868267230d49059448e4673220d5d1b404b6462bd60b130bc587f6a73230c0104b8835c414c208c11748c5b44682209ee9348c230475231ebb05dd826ec2f760c170b8b8d2464c2209b29248cd684165138919308856ca512320e10f3e4c24619c209e105c04fc46137617bb068b8209c76232611045a4ac463cfa16eb0f7585a2c1316175b04a587eac2bfa17510f31858127c231fdb1708c27542f1615ea9308c2ecc1916088b0af94c8465c021f669108c26ec19f53c1184af87d4c2e4934118bc887b447dc23ea09408c776c162530119e30858124023098b0fd54ff8610861f0297f0c5eec3ecd37e18454833ec15f609bb0edd8781c2c8e16e9044a824124bc30abd06cc4e78611821f0318f0c31ec14f60ce69f70c30fc17b60b6304c587eac2c092ae18f81833ec45c309bb05b34f38611520c710fc28274471c30a550b744a3862bfa30e18b4585d6a41c3175b12d04fd861516168b05254dd86100a0c0505b185d4256c315c10ba84cd86180208a905b387d9c19ce09bb0bdd829ec19f61ffb0683831ec11820b290b948788467413261860282c4c78c31fab04c582f6a68c30c01045482d9c3ece0ce704dd85eec14f60cfb0ffd8341c18f6302099d0c2c244f8123a18ba482ca27b43172905b38d68613761ffa92d0c578c2bf939a184dd8781a53430b2918d0c79242dd121a19090879f27d4316d10f68827bc187e0a451f804aa8610021e7d0fc685e3461420cc305c0859d42bf928a18f368cc0261431e7d054587e2c2d16084b060d8776c15b6178d05898330c3d0615fc9a90c79f43f1a178d053a8330c2bf9212185898f88613c616630afe4d8861a62262185f18247a744309bb0f5d4a8863cfa09230b91857f2784308a90b6885c8418e20b090b9885ba260430b290b9482304161216d113e0c5ba415320c7095e0c7ca43b6608dd066e831f25b830b290b94835243e1216e894e0c278c2bf931c19d8085e34153a1f749760c7ca43b66097306b9831a255831f290f3f87f7c18d13cc184be8590c3e7134c18400879f4156a16b50aef832fc68023b010b458306a4e830c0118a085ca4180e0a070bdd821ec2df60d2706b8824843e99314186008788416422e4186b88f6043e9926418454835c412e215d11120c24c42dd13c41860089e0416520c07050385eec10f616fb0693825c42cc2174c93c0c300418c2096119c0c25c42e9a3d818b7d8b6062f7609269ac0c25f42b4609a30f814a60618020cfb0ffd825c418c20b289b40c7aec177609bb0bdd833ec3ff60d07059485ca411520d7104b883064153216e89f80c21b416c60b129b80c35b419ea1f4c9d80c31b42d460b8c9980c30041152097106b882cc43e6239018f6885744620308c11080c5ba417762e018bdd8341a6c03097d05d982e8c10c60d05050f4880618d20d8b1600c2e2c18553401840087ca415161fcb05c0826fc18d1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298104dd8781c2dd226410f2485bec165217bb06034fad61a8a1f6f064f8cad43c462ab5847a87d32656b33f90eed82f6c2fb61fdb0b458262c1716178b053582dac3f5616ab0af58a0d413761ffb0b9482ca417122e350eec8305414ca0af904028321413a92e358ba2888d46d721e95055c82194164922358f9082d242dbe1e95055c8219447d1283596ea8c0d611ea0d4c901ac3004115216270693826ec10f61ebb0f038281c534208c096eacf254180135d59a8a89756480a0a8a9ceac7d342e5231d586938875610f60a069f6ac21644eaa2b55156a8ce143edd2ad5847a88a142cb21e07138c826ec2c4e1f270416877742cfa0c9d0486835326eab1e9d150a49d56632a335515aac7744143d33558f688d5543ede2d558f32889126aab1f2904548788c2ba21f6f0f328dee42eb608db0b4582e2c4a4a095d0f35830ac2c4e0d271a4a826ec10f617350f038785c2b6616e905c982d4c3c320a5f063487764142a0bf105e2496562c4e3a2104604a6563d3a361498cac7744143e1f6f138a82a2c3f16168b04258776c15b639849e4ac7aec121a08c09a4ac30042c4e092704dd85eec3d761e070b7d8990411812715996882002762b276516728c852662b0c69118acb00411b53d158531857f25a2b1e250fa24d45610021f610b7082e02522b08a70edd8789a422b31a104604f85613761f26970ace68445093615854585a2c2cb62a158bee859f2642b08f5051687c9c114e09bb0edd87aec3c0e0afb04038789c43ca0d4f1142835c4100225250f1187dbc3dc208e105c082d1415162405050f4879611520d5d06a68ab944dcb0a590f2c85ba255cb0c01059485ca412c23c489672c78d4126a0d71057d876ec114e2a849072c33944cc93f6585a28287c730a1f6e93b2cb19455093b658ba482434163933658edd8201a46cb08010f4e830a4105208090bc482e0252cb165b0b4585d6c6f723a249732c20a46ccb0b8b0ee5499962eba0d591e208ac1264cb0d5b1132c5e2c3fb633f89632c22a43e4e08a704dd876ec3c0e0afb04038789c450a0d710f1a82d14143e1f6f1e52878642dd23ea50b4585d6c6f7236a51e224fa963bb62ca519fc4da963cca0a6506a78297c2eba22a58b8485ca2794b34a51652c788c4a4934a58f94822a467f21ddb0b4587f2c788a0c690f32821943dd20d4f0b6f85ba42eba094905944d49614aa17849292c23d412ba1f4c9492c31a43f220b809092c5d845d893e25860082c443c2208c09312c2a2412513a258f3e8256c1ab60b8b0bc585aac3fb61ef904fc82c4c604b0ac31012c260c2bf93fc58f4e87f742cf937c5840087ca42eb608db056d85a2c1716084b05a5830ac3f1615b10ed88214414a22bb89762c30043e5217110b08834441a9e1f6f0460821643cca1ebb0add826ec3b760987052387c9c168e3185050f8aa1410e20bb1138c87864448a37b90bad8236c2d160b8b0b75830ac18d21e1504ea85a542f0a30789122c9014788b08010f3e82a2c2eb633f90bed82e2c2d5609f90f7c82f642fb20b8115c2c76e42bf933858b2d8356c2d16178b0bad87f6c730b37b919fc4a6163d3a167c98c2c7744168a0b050b8282c54117126858634877c418512a85847a828b2650b1ee9063448a161152165904ac85ba2690b0c01067d82bec13761dbb0f5d8229c11823705857a87b4414593b058f7485ba2560b0c011b4089d0411813d058f9485d6c11b6168b05c5828ac18562205063483544103136058f82830d416093a0594e0879f2540b16a30fb74c816107a167c9102c7ca42f321f9906344d0163f9624058b458e0163bb633f89402c7ca464c21e050efc87a54172a1f4506348afe613d209c499fcc358c162523f9840089be42d160a8b157c82e043cc60ae110fcc2c4c13f217db1b7cc2e2c2d5526f984008b5e43cf92af98400879f41516175b05c0857f415c21db90ffa87be4155616ab04d58262c1716084b0bf585f6c12363f0118e04b5e619561ddb04fc82be416260ae105618798c57512e7985d08ec026cf30c150eec8c9e413a92a798b0c85ba264f316eb04f585a2c1716175b0b558dee415f128798b2287dba60f30be3064f481e62d1616ea9fdcc31f45f731f3d06344dee63cfa0b231de44eee613161f1a95dcc31a410620b8091dccbe442eb53db98b2d8de441ab535b98b8a858624b730b8b0b9d4e6e640221e0494dcc5874183931b985c58256a43730af90550827e25d7308950b824dae6180208a9052f898a42dbd32b98600822a412fa0bb30b4987a4c1b261e5f04ef8dce4165226290b944dce618021ffb04038581c13761dbb053d87aec2d8e0917046085acc1112163506124f8e63ff609bb05b38d6024c7332111ac04e8e618f62a39853d8339c6b012239860087ca43b6616e50f72827942bca09d70eeb823dc15ee17cf04178577c3bbe093f059f85cfc3ce62bc9100c8788c18de1645118c8936410ca095f1ac082d9c3ece0ce704dd85eec14f61ffb1914493661802097d106c8da64165120d98600822a412fa0b890fd68fa642e52209904dd833ec148e0c890460856ec17760c7b0edd85eec14f60b4706838339c3e0608430b218914412be0be3048f835146d020d6d061f8e1c4164a2ae90adc82a642f622b710b74827bc143208849accc2a2c3f16168b04258776c15b621a09f4cc300412fa36998ffd8201c13761dbb0f5d82d9c3cf608c10f818ba442c860a43158c85c8241330c01045487aec3c0e3f70938cc3004720208a8958cc30043d763c48918ccd88467123518968cc2a2c17013519970c829342e920b2905b087fec13760b7a970cc300412fa298104b8826ec2df60b670bdd87c0c180e0927052182ca412c20d4c900cccfa471d13fe985d9898442b6609b305298afa613a615f299f4c87a4474123e9840082c9416d6176b0b458262c19561e8b13b8487a63ff609bb05bd8d8842e92090d05b04aba6157215b9048f8adc41a8a09ef0f718f38271d30c0104be8ce2466c21f0306378220c2c8a2ca916d4823041982) (ReplayFast.packedGroup 6 0x2d4c98d1c2ecc3cb60d5b04c585e2c3e360abb0fed8a6343be6083d0bc88db7418e20815067d87bec1376087b068b8309c60052723860087aec2d0e0d9904648e0b42da208c09a91ca6544e2a29649c91c300412fa37010fa685d343e060af5068682302744709bb04334a88e2ba61f029911c20043e521db31086822b418d208d1063e82c642c6217dd05058275417020b75053287de43cca08f90f04830826b871e0d0f814970e6d9a0d269ce1cdee44a86175b046d82b6c2d160b8b042582d2c18561f8b14a148b0e12fa0bb30b138349c1376087b05b38345c3c2e37430f814bd0e56861f289ba1c57cc4c2216d304d94ad0e1462210d063448d0e13760d169ea1c7c8c1a4615fc9aa1c76ec114d25439bdc88ea46a29294392c1856c262870c0105d987aec10ce0d170460857cc121a08c90f698227278870bb305b387d9c137617bb060b85c5c5f052043847a82d327f070c0719c84be0e4c2215f30f69826ca77070c591d068776c2d160a8b0fe58d4544b07250d0ed84e60e12fa0bb30b098768c13860bc30ae187e142d6616551941c594c2be522838ee88b332790715b31641c254c3e0534838ae9826ca490709bb0bdd833ec1a0e3a029041c79f464ba09cd04f182a0c2bf93b0385a585c6c1362165104f18784c751935038b298940e2c7a090a9c81c2cf418f929038b0987af419f61ea71701c2db41ae13603853e87cf44c793a039142831c410ba3fdd1afe8bff45006168b0eed8c8f25007313d04544c00e2be626110b2a822d25ffb08a9046d82e2c18562ac10f7485ba42e620be30f8f4d7f63e5208a90f0c832a43e7a16e9044a8dbf25dfb2c3d0ffd4dbf64afa1ddb0bed85a2c17160d2b0ff58346c2d36175b0b5583334195a09e317be4fdf615a61e3297bec2004101a2ddd0b50876841742089906aa82d543df2096e92bec200418021db3191e85d6c3eb608db066d85a2c13160b8b0bc58232c13961e6b0b2d82cac10361e9b058d859ac18fa0ccd0eee85f742fe60a0b0405832b417c609e31a1e87c7c149e0d310406828042d421da1044c8355416aa099505e482c4c3ebe1f450af8834243c46176505e9858642b8a3a91044385764118217bb0afa825ec2e413d3d8ae38b4f63b8e09bb0edd85f1c162e3b10989ec2f8c3f961f1f156085cc47609263d8eed8b3742d16340c991ecb774741a164504b74b0f6137615c69a1ec33943e121729141ec5864100e1dbb0f834ff763daa22050fe5830ac2d160b8b0eed8236c741a2ddd9bdc825ba6bbb0c690f9e829f273bb08a90ee88274411fe0a3f0b744bb76450a3dd09b6ec79f414c6385d05894ab76107a2cdc996ec881414f922dd8b318ed7279bb0ac105a84b3763bb61fdb0b4585e2c3f960d5b1102859f27ebb1f35114282acc4ebb26cd0f034ed763e460b1295aec33242b49335d8b458272a46bb09d10b744f57610021e7d0eed85f6c2d160b8b054585d6c2c360b810afe833841a461ff50bc64c9762cb60d2d063e4f1763cfa09e3041e857f470bb0c830b054a176544217230bad85a2c17d6171b0b2d827342cfa169d0bba48e7618022ded1e4e8574c752208c10b688ea7413760cfb060b831c44d3b1f3504d94ea763c0e0d171142898446ad93c9d8600825f45c3a09bb0f5d8781c16ce0d17046088a143e0626110b68834e418e2382d057d85bec112a1dbb0bdd8591c2c2e08850f21856ca5c3b0c01067d8305c57da08c10b68831c43e6a17d51142826cc120e0d0705e9876ec2f76178705a38205c3ece27ac95f6c2eec18f617bb053d8cab25bdb0935069a877542eca0c011ab68c3b413760cfb060b831c42da208c10add831ec3b760a7b0bc382d1c102e0ce713d64c3b618021ebb05c38351c16ce1fe7046085b4418e216fb0bdd8585c4f59356d8600878342ba6326d04dd87aec118216d1063887bd42df62d8105a64c9b618020cfb0b138305c18e20b4d065985b44118215ed0add834743b760c6693d6c25f4176616130f81835e43f0a081305858254c196539ad85e68a6b677721e5a98d6c2304435b1ebb05dd831ec137617bb053d8305c655b17170673898b2795b0c01053785dbc3ede0d57053b879bc19de08cf04b7858441a2208c11596c7aec17760c7b04dd85eec14f60c170b8b8339c14ba262c9096ca884173a175b17c8859f24c5b097d05d98ea444c2215d30f69856cc685b1f031216c294c2be5382d845482ecc2c261e070b4382e1c1a8e1fe7068b85ba4450a2611052a831c41b3216fb066485eec1af216170fc28f2a4136536cd843d8785a4d9b09bb060b4eb362f4a0ce5047285a3c699a1fae9666c8a1418e134cd85f882f22499b177504768582a519b1dbb0b234c3363cfa0d230f91857f42eb6168b0b2d8784c6499334d8405859f2469b0d7f06b68a0325a9b0c7d0f9e834b4179a171b0f8d8326c2d16098b0bc587f2c13b616bb1f864c9363cfa1f230afe85d6c2d16171b041e8a1362cfa0a8d1026c31f41a5a09cc97c6c7ca43f96083d063e87cf41a5a0c6904e682fa41936160b0bc585aea531b1e7d04f18784c2bfa0a83041e85f324d1b083d063e4ea363e521e7d0f9e834b418d20c2b05c58236c2bfa0a83041e82732411b091506024fc363e520c691a0683454661a167c9586c5e4c2f39330d8f3e8784c2c160833064187a8a4a1b08010f94830c4146229249086c22b47c1b0a3d063e4b8363e96084b041d8e8363cfa2a0d85898278c7a29220d8f94859f4581b1de906144d0363e521fcb051e831a2501b21251d8a85e445dea1e35049a8f7d44e32348504b885cc460f13df5860085e043f3a3495181a830042cc22dd51108825c25deb3ed506a78fdd4440a1fcb0615877442d160b8b050f8776c11b633f91fb28788c4cc93f758600822a42cba3075050f82f442fa22e75052c85ba43c0e0d0704dd85eec2c4e0bbb133a823025ceb20351d3a899d6121a30349d3ac3004115208c10f5d82eec137617bb0ffd8341c50eb377105944c1d6180208a906ac87b442ba220351f5a8da041182))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39cb0afe85dc419e21e750fc985bb272f70801060087ca43cfa1db30b8987c4c19260a930f5b82c3c3e1e15af0f9f831fc17fe1fff05bf82d3c5d820b8105f48354413d20ce50f90877142c3e16ed0b2f85c441ab20b451a3085ed46b0221ad0460878e470a126bb8f3e876cc2f3a28bb0f898224c3c652cbb8400879f4156a1eb504e64a2ee10023f3b0f94482ee1a5a0bcc9f9dcec2c16e217710fb8823c42f2e17b7067b827dc141e090f0b8785c04155220db05fb484ee3e523c3b0ed94b8ee10021f290ed9878041a022bdb1a1d8f0ee2dca1ee504ea4d0ee3e521e7d0ed98ec2c18d21f130449879443c6617cd04ba85e7257b708010f9487d5453b60c690f28820643f8217cc94edc20043cfa0b3f0afe835d42f9a1dc10fc1830cc65b71f6d0bce48b6e100209cd05e082f3269b70d170af94936e10021f29044885a44179920db900d8a66c12c63b9b1ab982c4c70e21ddb05ed85f6c2d16098b05c5822ac3c760abb0b258316c2e76179d04f18b2ac2f261e330b0582b4c12aa0b2505f182ee413f2305b8f5887f8240b7097d05b385b9c3e061e0d0b114ee6e3cfa09e3165585c8c1506179d042d8262c3e36370a94cdc258c563609e30f3e8b2ac2d060b8305898e1c43bb60bdb0bed85a2c13160b8b0f1d82aec18b6173b0b0585e7412aa1e33059282b4a56371e7d04f18b2ac2d060b830bc18c5cc16262e0d05ed8262c12961f2b0f8d82aec2f9a09cd0b0582cb42c2a091505a8828e416f215b0940dc56e43d721794900dc9cac3be609631df58d8ac67953beb85d98d3ac3c463581058982d9c3ece0bdb04dd85eec13160c170b8b825ac4c2215f30f698b3ac1aee08e51e75c2d4c2d652ceb8b0a8271269d71df304b18d5ac2eca08e50bbb835dc18ee16150adc827145956096b11b5c228c13160bdb05894d5ae435a3c4304f1830041152097d16558220c495629d3116187c0c16261e0d0ae982f6c2fb6098b05c585b6c3b960bc90bb082d342f6a1ef50fc182304172608530f59835dc182e0a1704dd876ec3e8e086718a185b1c113a0d1d0b7482b243bda22ab8b8a8f2ae198a0c249655c79f451c22dca9255c79f4150608a3102682f8c2e360bb90b45822aa4e57096319e58d8ac7a5608a3063b4f4ae6ae60b13057c85f6c1716164b0ee582f243d6208109715c2b241139362b8f3e85a0c17061783058982f6c2fb6098b05c58252c3e561f1b055d8772c2f9a160b05e485854122a3dcb051c4cf2e3cfa333116e54f72e3bc20b5096e5c2fac2e362d7292e5cdee418ed39cb8400879f4640a0c9d1d858e6cc2eb21f59066c824043efa0afd1ec58dd54173a0d9d1fa5879943d46083d1dc54fd2e107a0c7d0b9e87cf47a96168b05f585c6c6b153d4b8f9487f2c16d60ceb0f1d831a43ea60963068a8ee2c3d46344b04c582aac3dd60cf904ea8572446e5344b8f94825ac2fd61f1b051d82aec2eea160b0be68afe418a53b8b84ed8262c2fd61f1b1ac54f62e45160aa30fa74d62e2eea370a92c5c7f8419f1398b85d987aec177609bb0bdd8305c2e2e15f313088ec4a5517261111a187fea45171f4f0b5187db42f3a085b04c585fac3e3617751b85826f44d19370b84b1881324e173c0906944ec2e10021e7d1ab98adcc72162e730bac87d6466e5390b8bd2835545ce608010f3e85d643eb20cd90fe787cbc155e09af0f8082bf4701609650fa74e02e40161e650fa74c02e17c616ce9005c7ca4191e3af30654830f418fa173d1f798258c16261ddb0b4585b2c16d61e3b062487d4c15493ef38ee787d2417a622f30fa74ebce3e520c690f9e89a3245e716f9053285d84139e0a8905a9834a461e71ffb0b03826ec14f60d17048b8edce4c2216b295b9c85cc3f953373857c87d3a46e708a505f185e525ae7177510264d5ce2d56257385c585f6c52e7096305894c5ce2eb621738b458258c50212e738f948258c107a0b13063e8776c17b61f3d0b458262c3f96175b0f8d82aec18d20d150b05879f413c615fd06c1881326767080104fc82be4154235b38af082e024b67271504fc4e6ce10021f2918668d4cc6f720b23045185d6c2d160beb0b8d832ec3c263205041e831f464ba204d1d4682f3417820be912664dcce16c60be30efc820f4122a0c7d0b0283544751935338f3e8278c3c262a33122982a0c190639a30b4585c6c107a204c9519c20045442175b0b4585c6c107a2d4d192e881341782285c9019c300411520af10b78834a43b6d3bd3860a8301257a7221106384cf4e2f3a1f531b29886b445a629d31ab14e74e12a20a0494e9c25f43c0e0d070583826ec2f760a7b060b87d9c112e35a29169c200418021fd106988230419821ef505c085e241132095506aa82654180a086f0fa282ebc17a615c50b6887ebc16a609890f1c87acc2e423f91050b4d94e100217a50bb2821bc132a1f8906528226413420bb89229c79f42bfa1ea30bad85a2c3db53f938f068574c129a1f1d0af6832ca572708a904be82ecc2c261f850bc2835e417f21dfd0611822e4196616530571857cc110a1f0b04e882af42dd13c9385a687af412a615b30f598322c2c3a0d3d17894fc4e3e1615f29789c254c2fd937138b298305c2b653b138b29856ca56271ed30af94cc4e16ce3c4304dd8322c182e09b29289c225c14f60b069489c2ecc3c0e0b0704dd829ec182e08971d09cca0c19652a1385a482ca26427228504e8831c2782708010f94879f413c61e1316718596c3cb60d5b0b458262c2f160a8b0fe5834ac2eb61f1b055d85d2c3fb615fd14c6820f418a2250d0b288db74170215b106348ea3412aa0ca1044c4b38e3cfa30e30afe82a0c190633a29871c5d6c11b6168b05c5830ac5e863b0313464ad8e11da177499b1c30044e463a9d0bc08c50a6ac71e7d1c3185d6c2d160beb0b8d8596c1976083d063e881342cfa325d1d4682a0c179a0d150f288933270c71e7d1bdc857f42ede0a6f0bd782a0c1906228518d18ce8e7346168b0b8d820f4410535a38f818968e4c2234829cd1cbe34107a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d704468c47c58ae0ce51ff74c47e3cfa3a1f0b7e87bf4156e2aef05a74e87e7fde301f165d87c6c13161e5b05ed859f416261e8d19f74c07e43de0c57141b4ffbe191e15b70fcb85e3c3c9e084f1e1b4cfbe10021e7d055a85ad459761f1b04c58286c7602166e90f7c20043e522aef04488936c626e3a069577c8fdc2f22344f17e78bebc15ca1dd7047b82bdc3bbe163f11b787f6c2f160d5b0b3e83274559e316e91b7c79f4162622dd18078348c51c1396f8bdd8341c2dd1316f9627831bc3fb6178b0af5884ec14ca086504cf8257c15121f49069487fec2c0e09bb053d8345c122e3d4e97d7c20043e522c4f05ed87f6c1316178b04a58356c2cfa0c9d1d2782dc42f2e0cf704fb8283c121e170f0f0082aa43be6212f06ac8ef3c5a5e0d4505f1825da515f097d05d98584c3fce0d1704cb857cc3da61f0b04e18284a465f379711d08a8da5a5f0bb30b0987af4520609bb068b8e0ba425f0b9305a988c1c2c2a0d769317c2ecc16ce1f6704dd85eec182e171713088a4dc2be5382f9308857cc3da616b312078585a5f9f17b70417822bc786d3bcf860087ac414220911125b82d44118215d3048a87aec1776230704dd85eec17260c170b8b8edca559f0c0105088244411821ebb05dd826ec2f760c170b8b8b13c3fb6178b0af58356c5782167d064e8f0dc7a9f093f0b9f831bc42762611053282194133e095f05a982f4c2d65264f8b51831ba749f2c4f0fed85e2c1ab62bc11e1b4b13e619a0b129a27c76cc12e60d730f5b82c3c3e1e15af0f9f831fc17fe3f0f195b83004115216130f5e82c4c7fee1ee906a88587c168a0d5905088244411821ebb05dd826ec2f760cfb0f538341c16da16e90f3885cc4411f0be3054f4fc3e10020c010b0987af411de16a305898776c59ba3ff70b45832743ca20d5105458587c17020b4506ac8a40c3e4209bb0f5d823041912172906038903e2f7616fb04d38b80a601f171b0b2d8a1327fef1f290eed87f6c2d16178b0fe58356c7f7123f78ed98c4dc6c6e097306b982c3c14e622b712bb87d54556e1ddb05ed85f6c3fb62cdd0b458262c1716178b0fe587cac3e3616ab06ad85f3418fa0c75054685a343e7a2ec10f0a828542c7209f90477495de6d6e0c7d0f9e8e9dc18ea17cd0f8d8262c17b62ab69d3bc20043e5208ef0b5182c4c3bb60bdb0bed87f6c2d16098b05c585e2c15161fcb06758332c2c5616ab0af582e0418d2081905708242414ca09d50f7c8fade137216b90bca4dade1ab6178b0fed8aade162632b78b51823ba456f0a9d0fda859f4535a17cc925bc30041766161305088244411821ebb05dd886b4137617bb04f38305c2e2e1da31308857cc12a629378f6985aca626f22dd043a82f6c777217cc9b1bcac1c740e3a37905d831f2546f0c0110d68de5c44913c37921b8ac1c73953437921382f32486f1f231c1bcf6e47395283785db85f3c2e5e1eaf1ce58356c2f161fdb058985a8c3e9d23d78400879f454ae0d810bac87d6418ae0bb70be787f3c2e5e1f2f055787abc135e09010f80878bc191e39cb0f2d8256c1ab6098b05c585e2c1576164b0b5587f6c16261e2306728d55c3e9d2d578bb682bb26aaf175d1d2b87d5410ca160b0ee782e4c6f2e0d590b888fcc274af305b067c4a95e440e1e2316938d15a78af0ce50b474b15e19ca0b4e9a2bc76cc3f6639969c2bc2d4c151237970b944815e132a09d49fcbc56cc4eba16e89bcbc7fec2c0e09bb053d8345c122e38909ecbc776477a52d979a8a856c26b2f1e1506a885812732f2d17049182a8c2e4634971583859f42d3a3a978f3e8e81c2bfa2cab0bad8981c45b534978400879f4156a17d70f7b8577c137e2cbb0b8d87c6c2d16098b0f2d859f4106639a2968bce59c57820c7d0b3e82cf42e7a0c9d17f38a05c59761f1b04c58216c65b532178b138305c112e0b4d130882474136538178bdd85bea502f37b9180bc5d6c2d161f9b196d4bf9e3cfa25e71b73884ec3dd6098b0f8d8813413c60a8312294979e3cfa177d067e8b2ec3d461f1b04c58276a6dcf2ae7051b82fdc73652ae7840087ca47ace0b710bb887dc411e20ba90bcb85edc19ee09f705078243c2e1e1e010b8082aa43eda20da9eb3c2004739616010fb68ee6a72cf1e7d0b2d8796c12b60d5b05ad85a2c13160b8b0bc58212c2d961fcb0695822ac14d60b6b0f1d8252c3e360abb0b2585d2c3fb61deb126d8b2ec42762b0705f18778c13c608a30541827342f9a08cd0b96834b46dba0955068a85854122a30a7040082d44782615b10b8083042614f08010f94828043c020bb9063485d1411321f530b92829227a4f176d0b764b49e10021e7d0bd287d54528e16010f0083404704e222706ba8228c19060c6f1e834889e3cfa3a07116d8ccc464b924279ddc82f6a704f1e7d0ed985c4c1ae61f3f05ff87ffc16fa08fd05bf82d3c730e175d0fb682004650e098b0415858ac3b561fab0f8d8b31c18fa204d0f9e82f043f82081917604b31e12b60b8b0aed87a8c14ca08650fbc82f8c2cbe1edf054f877e415121f951ce985c441ab20d450b0f8ba1c2e5129478400879f43eda328704c587a2c2fd61f1b0fad82aec49b62cbb1d4385c4c3d6e0b0f0f87856bc3e7e0c7f05ff87ffc16fa08fd05bf82d3c1702177506ae87c84530e398784b2823ba530f204d04ad82e2c2bb634869743c2c543ff63f1106034ea1e3cfa385d1d024ca1e10b61e5b0b3e828cc2f3934878f51886b414ca08651f128597c3dbe2f078600886b4640e088904604ac1e3cfa330799988596a460f2e0705ed4f41e620e09cd0f8d8262c3cb62bc11a994c41e119a39b30f2d8b81e13160abb0b054981e2d16325c9d03c79f46662171a9903c7d244e15220785898776c17b617db0fed85a2c13160b8b0bc582a2c3f96175b0b15825ac3e36179b0b6d82aec18b6173b0af58356c57820c7d0b3e82cf42e7a1f3d064e8936c13c62e3b165d8c3ec3eaa1f6d0bce830cc2c1528fb85878bb0261f7213b105d85e4410021f290f3e89aec72f6) (ReplayFast.packedGroup 6 0xbeb0b8d87b6c18760cbb05d58582c6dba330d0efc8314c2eea3d9731a053c46d6227b1138888575c166e5d10bd88c33dc141e5d10b588c7ca43cfa1db3046e8337415ba61c10fde57446d9025910b688c79f449b60c9b1d0385e2c190616bb0b0556446e22215b7067295842e2231f29063487f2c18562b730b4582e2c197608db1e2e5584610021f2905b887dc411e217970bdb827dc3c0215b723f082fdc2e22175d041e97f843c46245eb208de04444121776bc08c278c18ee37b9045187d6c48d2098b0f929ff8612761f52aff0c2c4c460e1df305c9898bc6b02232ea3f0c2234cbc2083d25f05af867a861e7ca5f0d4f84e7c316a3063b54f8618020b13118382e4c3cba21ad11979d78612220a110460597863c460b131c388f6e417b6098b04a587c6c16ba083d0fde82cf4460e1df305c9882ec2f223bcf169785cd417aa0d451457826ec3ff60c17059485acc3e9217530f9285ddaa9c308010f948c37c71fe54610f408260416e217710fb8823c4175217a90fd485e5c2f6e0cf704fb8283c121e170f0f0085c0415527960a9b0c5e9418ee083d3b30832743d3a0d9d05fb9b184560e08a31edc5e586d2c259618f32831dad2c34661186682fdc107a7661064e87a7418ee6c6104518ac1aecc31fc90b3e9998663721dcaa330c2c4c7b7217db1a9f82e2c10ba1dcb0fe48367466be083d3630c31f4167a173d106d5518610021f290f3e90f04195216a90f54826a43dd20c3d2cd0836042eb20cd9048087df473961e5b06ad8262c2f160d150fed98e84162553a18408830a2c7431fd336d087d3afb4317f105f88314adb431e650b5187db4689555a18bd282394139e0bf104e2566869d421e7d1ce58f0dc560e3db905418320c11460d151e8353a863cfa0bb3065a820dc2bee162f05ef856fc2f7e087f0bbe833f4c0022cbb1a9f8c81418fa171b0f8d8226c19360a9b064e82e741b3a0b3d0b458262c1716178b0425832fc3f9615ab0f758276c17b6163b049585aec18d60b130ef98fc341a2a1e230f7182f8c3cca160b04ea82c7c3bf20b93062985a546b2e0bf10ef782064128a17913010824d41a6a6421119f9c88413760d1704cb857cc3da61f0ab910c22a417660cfb060b831c4196617310f6985ba44a2615f2b210c2ecc3d760bbb04dd85eec182e17171589832cac0430c0110d68f4fc115247c10b7488a142e622bd319b151f063c0e29d304dd85bd42c4e15a70f338305c792543c18400879f4a50265c104fe85f5ce80155c185e98a8facb831f290f3e876cced8208dd056e85cbc578261c19edc8796c560e098b054187c6c139976c1840087ca43cfa76410bac87d6411b20c570be7824043efa39cb0b2d8796c12b60d5b05ad85a2c13160b8b0bc58212c107a1fcb06958366c12961fab0bf587c6c2f360abb0ee585aac3fb61deb06348823416261f3d21a087d3aa6830c65228058d0616a217cca1a0c76cc3cca0cf90b518778416a217cd05e685dd42e5a1e9d20a0825543fe6089904e48b55a82831f290b058275419da09190fe45d906d48209d706378799455fe30e11e7f5a90610021f290f3e876ccd9023c371ce58596c3cb6095b15838f6e42d16098b05c5835f41106168305418320c3c461723045185ecc107a0a8b0fe5834ac115615ab053582dac3c76094b0fd5825ac3e361dcb062d8f41c18d217cd0faa8245417c63c131d46857e416a20ac10ae088d9418520c9d0467879bc14de1f6f067785dbc795a0d57053b825bc2f5e0baf04a28cf4aa50308010bd291204150216813640c255c107a24db0f8d88dac740d4481af009940479fe168b0fe5834ac11560b6b0bad878ecae0267010be78abfc18dd57018bb28337ace031f29063487cf473960d5b0bc587f6c16260be30ef18278c9a0217650ee753406544237b904698d94aca03176505af5140610021f290f3e87d6419b217cf0b97831a4132a1f8905925780610021f2904729b0041b0217cf0b978273c79fe39cb0b4582d6c3f96084b0b0a831a43bd62056b600cdffc100274018aef8340411026001041e8b2ec18fa171b0f9e85a2c680160018f2d8262c107a1f1b165d4dffe3cfa3cff0b4582a2c2eb626ff05b7831bc3f5e39cb1e1b8ac1c7b72083d0b0a8214c15063d06937fc9c5445fe2aff909d8dee45b2122ff94b2893fa79ff16eb0b2d884ec49ff2bc11ce54e3fe3f661db2947fc2004187a0a1505f8877143cd60d6b0b4582e2c15160b6b0f158acfc10321e5105c04e5fe17a60855066482e9242ff0b671e21826ec19163712933fc7bd411813a7f84548781c170e15c7043385ba419920ba5044e87834121a0978903fc22a43faa0c55042a8a44c2dd13bbf8600822a412fa0bb318ef8305c142e09bb0edd8781c3e8e15c705b38345c132e16c70b74898443e160cc90af982e942b4a1653043c87ee4118a1f03046087c54167209890b124ecfe3c0e16e8959fc26e4109208a4919fc30047a7f0d110b08823026a7f0bdd14c2494fe180215c7126f82e94158a0b89056482f2411820cc106844a8fe180208a904be8c77c182e0a1704dd876ec3c0e0b670ed385ba45bbe08790fdc87c0c118209530b7a85a2414392ddf926f8816c3d120b530b7a8287263bf097d0f59826cc2ca6095313088f10c162e1f030edd8783410f21ee70b114937e3e8e15c704628269261bf083d168f4837e166e0a0f0adf8e72a6ebf26e5045449d7e7c4a0c7b151c8957a66bf0cbf05fb8ec2a7abf0bb3048b8225c6e85255f94af825f272bf0c510ed84a57e3d760c7b1cc58ea4413760a7b044585b4c182e0ce71e414897e7c4a0c7b151c886b268bf16a30b374917e12fa259f052c83524465e0b2904a98594c3ff616071e21826ec14f61f03068b8245c4b45259f8454825f4793e09530b298a74c788616e90f81879643e1215d3153485ca2793f08a9119787cd43cb23f969c4fc7d2417a60a8905a98c3cc5e3f0d5904944dc7e3f4a0c1504ea4ec7e61e60928958fcb0f4182d331f85a9835da463f0a89187985ca25a3f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168b04c582e2c2f160a8b0b6587f2c11560a6b06758346c2d36175b0665858ac3e561dcb0b558586c18b6173b06ad827e43df22bc10bac85764dc9256c9225499924f8521fb3040087ca43cfa340d051e85f743e320919053e994a4179217c13a54c34241702083915c2512a63e521ec927e48e3fcea520cf705078243c2e1e15a9140d909242fb208390b3b835dc3eca0b15054483564168a0b530b1282b1c2d8e09bb0edd8345c3f8e3b10ba94df0a4137a6529840087ca43cfa1db31e228d034147a17f3041e85f74172a0995058c833343e8a6a893514835f42f720ba106565a8a63cfa15fd3fb887b0c2d860b8d2c245f0a610021f29063e87c6418d23eb705c085f043b820818ac14c2844122208c10f5d82eec137617bb0ffd8341c6ee20928a7e4c7ca43b660a7d0b3e87c6450361fb30f3e8d03416e217970bdb827dc849217d90bc1820e42cee1f8d06bb82fdc162a1f6506ae835649ee171c9867d85bec137617bb0f5d8781c180e0927067288792ad9308010f94879f419021f1105cb8295c2bae1fd7059b822dc156e16b70b0082c042d521da9140d877cc2bfa08830bec8260c2f06083905c182d5c460e0cd70bee82c541a127e490fcb8356415121f6531a487e34146e175d27b858d2612fa0c9d05a9858944c5e0ac70b6387c0c13761dbb0ae9965261a2e0a171db9525261ada17110b94835c48293381706035f92617920d250b245b9262f661db2a724c25c42e9a263911425992610021f290bb887dc4179215b6a524c2ca47fe20b490460589262e220bf6a124c20043cfa1ddb0bed85a2c1716175b0b55857f42eb209f8ac24c78cc2f39684984c38291c11720884a824c22a412521ffb0403826ec3b761e070f838a9e2af1308010f3e876cc2bfa0a63061c85e0c10720b83058982e043fb609b905d085e2c760215eb04ea8282c1a2a2cdd05048f49c7efa179ca8c4c76cc13d617db04ea8302c16256e8984b1820f416262427165d59a2610021e7d0bac8d5cc13f16a8984008332c12d658f0a944c7764182a15c4a144c7cd42faa375f0f038241c1a0e09bb0edd85eec182e1dc704639222617a615a50b5982d4c1189408985e187c0afe131f19053e57c2617665df13ab883154650557098fca977c2ce1309950f9251c26180208a90b9482ca419121f0906a485d24620143098600822a416ce1f670673826ec2f760a7b0ffd8341c18f617290594835242e9260090b74504263c920cb106cc57826180208a904be8957c85e217290594832243e1208c10f2497bc2e4130c011d14822a2c413097d0ffd8581c13760a7b05b38345c122e261104d98ffa43ba61f02b404c5ca41652174925f898026161208c0a004c22a419f616fb04dd85eec3c0e0c0733f8c8a942dd147f18fa482f4c74d15bf186a987c0ad7e30c950af952fc6180208a906a485d242dd269f10460577c63e920bd336b882ca43ff609bb0fa38571cb3e308c50ad25a7c63c0e0b0714e9826ec14f609f5190b5fbc6192a28aeaf78c5ba43c0e0d070583826ec2f760a7b060b87d9c112e4af19308856cc12a616533c7850bc612fa1ffb0b038de5c13760a7b04a98594c16ce78f19eaf87c0ab1e315c50ee285f042c1170f18b4582a2aa1e30bbb0460583c63c2a09d4a078c2b846b657f718400820842c716f718aec93dc615120b530b1282b1c2d8e09bb0edd87aec100e3e250b9454dc6174a2d3d126f50dc610021ef90f6082be2dae30a8905a99d5c63e920bd31d8f595c672fe16e8a2b8c56841701797185b082302b2e317310fc25a5c62d8e336504945c5c643720800a8b8d5384173217990fcc8216418b21755066a85b54c0e20b130eed85a2c3f965271055b8a3eaa4e30801363882a042d0208b73b985b1c6c8e20bb70be785cbc4409647184009c1c43dee15df06808220468017071af98824fcee6160718f1196ec415ca1dd7057b820bc3bbe163f049f85cfca062178eadd8c20043cfa66b106c085d6411b20c5705db85cbc12021f7d110287f2c2d161e4b0bd582fac2e36165b065d8301416a2083d0b0582f342f9a0d2d0fde82a3456c566b184009f2c42fae1ef70680822046802168b0b8d820f459757cb1a658822dc156e7730a658d7cc42e261eb70f87856bc3e7e0c7f05ff87ffc169e2c57047785a8cbfa20b7eaf98ddcc4121e1eff38885dcc6b66216b70b8785cfc3bfe7110ad98d3f4415ca09d70eeb823dc15ee082f0eef858fc2f1e503105898d6643bb60bdb0bed85a2c13160b8b0bad87c6c2d56161b0672918c42e22165d33188268c44716631b1c8918c63fbe0c6f0400879f46766743105c082b842fea1ef91d80876e410ea15fcba18c20042bc20c750ee087e342f7a17ccb418c300412220a1118d6540c63c460ce5132787f7cbfa3175d31c85bf463b8209c4a7e8c7ca43b664f11064e85ef4dca21f5d056e834dc2e6e0c0f0b07822bc3c7e1dbf0b398793cfaa20b130f1182f8c13c667510672947446f720b6ea8e8c20043cfa175b0fad8236c19b60adb0b458262c1716178b04258792c2f56171b0f6d85dac12760bab0b3587e2c45b60bcd04e6877e417020b51054182a34180a1f210f51879fc2ef21dd90b8885d1410be1f53178385c9419bd67519510826742d3a17230bad8e81c2d1622db04e682fac2ee97d518f3e8776c17b6168b04c5856ac2eb6094b0fd587c6c45b60bcd04e682d4417c61df9060285e0c53816e51840090e441626317305ed8262c12961f1b055d8936ce2220b710bcb85edc19ee09f70507878042b6e0ce50ef98582c1726097d25c899e4417ee262f1d028220c10a631370f81835dc779e15c3118f59e464c5e3580a3c8c5ca41652088935c8c5d2411814b9186008957cebc2245eb1c8c5c4448bd4391840087ca43b661e2336889c4443ee208f1067b8283c3c0215b70bd9833943fa65a9123488776c2fb6168b05c585d6c18b66be10bce51a4617c609e3394856a46153a0bf70b8899042e523629139f082fdac523088d12e585d6c11b6168b05c58792c2f56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179d0b3e829f4f88b0a3d06348282c3e3209d4ba22c79f42f321f99202298114105e162f0457857f4462a2204b022d36148f0940458f3e832fc55826f85918a857f29f0b097d067292bc2af0b08870bdd82e9a8f0b0ce52f045ee1618020ce512af9d782970b7d19204c9a7e411ea59f924c2857dc2c5e4804a6c2c33944ebd758584e182f0c3f096585841187c0a8b0b1f0918d05e616112a1f090f1e85862930b6e8538c2c8814a30b1fcb061585a2c17161ddb2c0c5ba16180208a93a4282d0415e216f1068785c4419ca0d290ffd8281c1376087b05b38349c1ada4c859ac087d32e90b4b050b458596c3bb60b1306319ac142ec27f0524025421617660d1704cb8fc4afe0b0c0104be82b643db20b4506ac877447ba20b05146682bead60b4959372c52c161802097d0fe585d6cb00a0ad90b6c87b642d5e1f29045482d141ab21dd10b888f744aff20cfb057d85bec6fc209bb0edd85eec3c321e5506a38591c180e0c69068a82c14120a0c63041a82c4c16521fdb04a482a642f160bcf06c2857ac3d9e1e9504ea56016dff229653802520162e224ff8b802db964fff20b8b2002c5f6c74197ff98f3e85aaca2b16ff98bb093fe6168a0d5937f455fe617660b451ee89b7e419f60ce33cfc52fe612fa0bb305d185e8c3f46086305fe88d32dbf30bb305a28f744d0320cfb0b1e9e7e6137634daacfcc31cc3b6569f9adec9dae498f262f9277c98fa43f16084b297c5bbe616a630f2a77cc7f7c1afe092f0bfb9ebe28df3441911025ebe61ab20b450ee8969e419ca4708a97cc2b6c741962f98400830043bb60bdb0bed85a2c13160b8b0545829ac2eb6096b0b6d85aac18b663e90fef835fc125e17f705a2835643ba25a792cbc857643d820b810f90822848af208c10644857d42e42167b0f3d826ec3b761e07057d8e80a8af31ebb124182eeab2f308010f3e82be4e2e20b810b6082704b8f215fd0adc87d143ebe2ceb05b285e7c15121728ad3cc7fec180e09bb0bdd8781c2df60c710fe88e80ab8f30a63158687e0a98f308010f3e82ecc2d6a1eb50afb858bc2f7e0ce505a2835643ba247090ffd8201c180e09bb0edd85eec3c0e0d1704cb82a5c2df608271308831c43fa271b90eed85a2c2d360cad0ef982cf43dc60be30af982c7c3da616550f855c6e617660b13063182f8c163e4b190af9832546a0576b9840087ca411521e7d0ed99f764bc720ab50b5a8577c1a02177d065f8ec0418360a1b0b0d8246c19ca168b04c582e2c10961fcb067587cac12d6095b0bed826ac440a0b1304fc87be43dc61639065c85ecc17e60c0b04059462418fa16950f8c87a142f2a1e25063482c7c3b8a1ee904a2857c41ab217290ffd826ec3c0e0d472cb885ba2bc7329652b1c9b964d8324958ab1cc776c2fb6168b05c582a2c2d56161b04fc87be4dcb208010f3e85d0c3d861db90adc87ae417021fd904108ec04f2d2092f0faf85e7c1ab21dd105b282a242e521ffb0403826ec3b760b670b239fa62b7b308010f3e85d84fbb246d90b179d764125d7dd98400879f42bee17f73aecca594dcb249590b4582a2c2eb63a0d0bed82e2c2d56161b3c4c50766f0d21fcabf6cc776c2fb6168b05c582a2c2d56161b284c51b6610020c010f94822a43cfa1db334ac82ad42d6a15df0680822042efa0cfd065f8ec0418360a1b0b0d8246c19ca168b04c582e2c10961fcb045587cac12d6095b0bed826ac440a0b1304fc87be41816080b0b1c82f8c17e65189063e85ee43e321e251a60877143dd215f106ac960a2d2b329652b2c525663cfa0cab28acc2b0c3df161598f3e888143f960ac320b45b9663b6617b3063996962acb31db30bd9831cc13c65a59bdcc82c4c3bb60bdb0bed85a2c13160b8b054587f2c11560a6b06758346c2d360d9b0bad878ec1996162b0f9585e6c2d56161b062d85cec440a09f90f7c95e2412aa7528bdccc79f43b660a6306058202c2bfa175b0fad8236c15b6168b04c582e2c10960a2b065585bac15d60c2b0fc5827e43df2220520ccdf0a413a97e998400879f412fa1ddb0bed85a2c17160a8b0b558586c13f21ef90aec87b0c3b720b810fec820847602179f06bf82c543e0608e304425e26667661ef90f61876e4a7d23b00a84ccceccce321ef8a04cc21cc3b657f1984be87c0c496e08e30621832544a0567198400879f418721783173c82e02963308a90b98859542dd20895045a5f4663b6608733bf49f8642bee162f0bdf832fc19ca591993af8917c923335810fb390c242f760d071baf5f8663b660c733a0c90864ec331f290ed98202c14160b130fed898f42f1615eb06ad9fc2413a942198b3e8b3742cb66c198b45930662eb63a0cba0cc5e64a8332205131e9106618560b8b2c0cc236c7419681985a2835643ba20d6d1ee8878b46a860afaaff4c26ec2b4d6fe986b69c7247ba177e98ed995ba4a9d243e90639913a2b7d31f2d04c65afa63f1a178d05d094fa610420b80b1f4d03c4100143e98ed9859f414fa0c730f94876cce3d2168b04058282c681a0b130f8c8f842e3d34b690ed9547a63b667ee90b4592da2fdd31f290ed9859f414fa53691a0655ba610021e7d0ed982ad42d6a15df04c68306c2c36168b05c587f2c12b617db11029d3a6669a0b12aa74ca5942bc25d68a274c79f4440a1fcb061585a2c17160cab05f58306c3bb60d8b046d8cecc162609830afe82b0c198643710fba8263296d31ddb39b4c202c162553698f8c85fcca31225b90699575a61002165b14b285a2c8ad155698488831c2cad331d506a6515a615c22d18bcb4c7c7c128a17eeb4b4cbf846b0149698f36877443ce151698532821943d3d41698b45832ac3df15e6984be82ecc2c2616930f4985ff48cd31da30f595e9a62d160a8b1a8a5a9a618020b290510824a2a4d30d490494589a61802275f2f048d60416ce0ce704dd829ec3ff60c7b11245e1a62d160caaac34c202c3b65686985c58236a90d308293330829f2a0d30b4b0b4585a6c19597fa98400879f43b661ddb05ed85f6c3fb6) (ReplayFast.packedGroup 6 0x73350b8c82c6413aa1fad0505831f2fb6b1f29065499ad4dd6a0d150400876cc13aa5b3506859f2d410020bc9040c87a8417027e490ee0833e2dd6b1f290ef4830a4137a5b34b35ad6cd4d56a09bd359a88832d56b08010ed98345413aa0d0b3c5a9f2d63be20bf13ed082e04e96b160b1f5b8358c2c720cf8bc5ac200417920c29040c87a743b7a2d970f098582c752e0be30629877e42f2a3d9704929bf443ea15b358fd68f832d66b1f2905de8b032e66b08010f949e1543c32236512af988d4e46a169504aa8265412321f5f05e4820a417a67635371a8b65c18fa083d15b099f52dc6b0d1305de8582aec6b0b93062987b143d660cf9060b832e41376253eb91ad4b5412260c7cb11ac30043e520b3d0f8c83464117a09d505e487d4c2c2a179f0ba28342416a66709066087d7c11820bd30bd0821849fab1eb3044e8e88c182d67d5860087ca41152097d0ed9831f43bba412510bf94b5412aa0b95048c877e417921df30405820f42be216050b3f833342fde0cad0ee8820343e4208c10b108287412a61f0314e98f57c2dd22285053d82254150e1618a96ad23543b6562d5b26a9b95285ab15c70ee39735613761dbb060b82c5c692154d58496945c2c9ab08ef04ab87d3ce1aa096eb46ac21f491ab0a0b04ea5c35618da1f2306ce9195418ee6f54afaad5d54d7c16f558637859bcc8aa57558bad87d6c11b660e50b458262c171609cb05f58306c2cb61ecb0615859f42fba08010f949795419520c3d0ef4888342f920c650b24828043b421f7506c6579565f721f28b72ac29bc3ede168f04679995619ca6830a32ac26fc3cfe2bc111dc9af8294ab17990fcc9e1543e9e08ef0f94831bc16de0957063b8cc54c8ab096f0b379af82f0ab08a3059185a8c16fe0a370f1782fdc8089405584be82ecc1a060b030b8985a4c3d2616b70b878223c135e173f043f877fc9e2a4d9521cada6542efe16a306775b6562cda5b14a6cad0a543f5a6594aacac303412996595a54a85d3c9d2a619534cac7acc182e09bb0f5d88cfac32b177f06ce833bc3cca6e9594b290fa29d2b164506775da5611521ebd0f86834743e3a16990b5e5aa5611624968a54ac7acc182e09bb0f5d98452852b1e7d042c85b543daa22050ba787f2c185617110b4582e2c2efe0cef06558776c11b60c6d30ac827e4404a0b12a78ac5e941a6a4b14ab8ac20a4441a0d1906345ec562c8a5924ad8ac3034d62b08f504a652c5619ca0cb30ba78305c19de085904dd859143d766515063694452ca2b2965388a88cfc2efe0d9d21f452456cb8a2972b88ac5a8ca22b233f0bbf58456ebc20c00a08acdd7cf5c97e15860685d32bc2b097d290a87cd46ebe1e07068382c1c137617bb053d8305c3ece54e4a90ad27944c2262e53b72825f43ff60c173d72856cc1a0e0b0706a98794c2f760a7b0fb39e3c2a02b0bbb1b9498b92802b261123f25ff962b66275d1baf5bf961652172906a485d24e41167e5b272825f28fcb0bb304d9856cc3da61e530af95cf96861221ad34f287fec2c0e379704dd829ec1a2e091713089179613661ed30ae98d0b2d3cb68090600527961a2e1717044b826ec2f760a7b0ffd82eec160e7ae4bb72c26ec3c0e0b6724729eb96180208a9059485ca411121709108a58b9612fa1ebb063d826ec14f60c17067395396ce4a15b2b272c26cc2b6615d32df8563968f220c00b472c5c4412dd48e58b03829ecee4950e5b9b28914ac1cb175b046d85a2c1716165b06158cb72eecb0d0f05bb880cc3ff6160704dd829ec16ce7724b9b2c7d0c3cf9536586b282752c6cb4bf9067f50d9612de176f0fb7833bc3cde5c6530225559610021e7d0bac8236412023760b4b2c32243e122034b8b2c20043e521e7d0f40826042ee21f710afe87f2466ba175ab332c2ecc3e6a17d51baf8241c160e1dbb053d8365c112e3f12be32c358c41195c658bae85a3ad8cb175d0fcb531962eba15b6ba32c25c41ae21731069889c62f0cb175d05475619614c61f930b05521963cfa1db305898202c14c60bf30b3e857f412b608c305c59ee92cf4b0963156e82c4af74b173b0b1956e9616ba095d052752e963cba0a5d052754e9610021f290ed98202c147a0b1305ed85f6c4c7a098b05c58346419961dcb0b0d85f243f1a1fc1068450696176615c7068b8afa42b494ea597f085c5aed4b0c01045482d042e820af10b7887bc42ed21f6906878223c1082085d2652572963f1a1e83058953296924a1db729928356412521ffb04038581c13761dbb053d82d9c1b0e16c73d929949416ee772584be8de5cce4b1e5306a99e3c2f64b0a771e608299416ee732585a982892a64b0d5904948201c3b7616c7053b8299416ee0b1523e2594963f4a7124a292c77441ab24948ac92ca594cf896925a1128dd52924b1e65053b5c496c4121f76a892c7fb411ea080ea092c569c3b4e09bb0edd8345c142e5625930899896136615b304a99df12b44b165b06ad85a2c2f16175b0fed8e832844b165b04ad85a2c1716175b0b0d8d482a84b35153212c2a2c884b1f8b0b458212c3bb652f8a412c26ec158d70258f3e876cc16260cc30bc68202c2c3631b90b3e5df1612fa217f151159f16a3d2167ca3e2c2d4c18497bc58b0682cc467016bc58417858bc165e08af3ae28dee411b60b8b2962830ac440975c59c1b8adcc440965c58400879f43bb617db0b4582e2c1516175b0b558586cc7d21ef93f6c857f43b721ec305c0831d476017ac5b8b882e02b58b343705895ab16162624270ee65cb16127a1618a962cdee42eb6168b0b2d8e72ab98b1f3104b85b31610021f2912a18b65c3b62395f0b288aee2b18b1ecd062e92e143c4616a305518228c1646534506ac935129e8b1e07068382c1c137617bb053d8305c3ece089727c25cd16f70a4784a9a2c25f412060d0f049f85efc3dfe4bf8a6a2d2514180208a905a082bc42de20ce52178824a2928b744530a283394972161458f94879f43b66082f0b17822bc2bfa175b046d85a2c171616eb0fcd8596c1856))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f5d8600822a415e209f1289255d761a8a300ab3aec2a8cf79a7b14bdaec25b4fc295b5d86b68aad2d6bb0d6d047a877443e9a2e41170a8589afabb0b9d38fa5757611520bb3264e961743d6e1f0f0ad7831fc3ffe0b7f0f6f886b4467e0bd3198990bd4a85a207f060b8585c137617bb0f0387d1c2b8e0d17041385ba4450a26111cbf83324f93a15a5055e823142be61f15045a83514411d585da02e82abce13a1e650fb7541763c0e15c732b8501761802097d10bf94e7416b216d904ec8795c10ee0bcf05e99eab42b9e1665384e54e76bb3a759d0b2b936741aad5d9d8517879bc9b3b1e65384e5d676435a42f524ce9c2743cca1665053b9c1b2933b08a905d987edc3b9e1e2f05e988cfca85a207f060b826ec3c0e15c7068b85ba4450a0cc91cbf9f274c53b0abd214ec77cc2be57c9dac468e9fc130a720ca64ec22a412fa0bb30b4987a4c1b2609b7044794c3413bd709d8600822a43d7a72ad28d69d434ea3a0af104f88343c2fee0b770fbb9049416a60bd3060e820743d6608f5050b877cc3b760967069e5d476180208a9383696f344e2a29650ef9828f418fa0b3d320e832dc1afe0a5f0b6f82d4c17a61eb3060b8785c1376087b0f5d8781c2b8e0d27119f85ba4f09a0cc91cbf87bd49faa0d61046059076435a217f217a90494ffda6fed05e99df143ebe1ed723465ffb615ae738d0bcf5bfb611520bb305a987acc182e0a170b0b826ec3b7617bb0f0382e1c1a8e15c7043387f9c1a2e16c7045385bec2be651ed0faf87b5cdd1a16e90f7a8c50aa3db0c0104549b5b418aa1e9104c88364417220c410b1b9aa349eda64ed2a7690bb43c1a70cd3176c35b4d62942ed84be8584c3e060a130b7a825b4ab2954ed86a283612c9db097d0fe185a943e0609790b7a83514e19a0d6d0516879c412860a35041253db612fa0ba50b8e87f0c3e0609790b7a83514e19a0d6d0616828b43ce209ed04a19e7d2dadb08a9103f915b42f3e233f2916515b6180208a904be82ecc16a61eb3060b8285c13761dbb0f0385a1c170e15c70b6382b9c2dd20cc91cbf921b49faa0d610511823043e0609790efa8262416720a1d05a1858943c160a353546826141b31486d859e8f832e0db08a90fd7821bc3ede0d5705a982f4c40fe1eb31fae8305c2c2e09bb0bdd8781c2b8e0d1704cb8209c2dd226111cbf916b43e2a08b52ad6c3514cb5b0be30bd7516b612fa0bb30af982af43e161fc32a06546b61802097d0b6c827643cae08770b578573c179e0bd33d5651ab66a463fc4bd56c81fc16a609a5158f87acae55b0c0104be82b1417e20a15245685b6413b21e57043b85abc179e0bd3103f90b54134948ad84549f8b43ebe096f055f858dc2fee0d7f05e996f3442fe207f051e89c5452ca0c7d059e988b41152097d0f59826cc12a616350b9a87cd44c221f0314e98f4f4162e16e90edd8332472fe0c67051182272fc5b08a92be6821bc3ede0a7706ab879bc17a6484d10bf90bd4467e207f2916d50b4c45b0c1704dd8781c3e8e15c70b748231456b9542d8454825f43d6609b304a9898443e0629d3058b878342dd21dbb05a68332418ce15ed0f8e55f363be60a3d3ee69ef364e2a5bcd854587e2c2d16084b0eed82b6c879b37b91d065f736180208a914b2831f4167a51cd236685bc413e20d0f0fbb82f4cad9a171ca8e6c300412fa15b505da87efc2ebe0bd3068e95b3610ce5cd5063351b36180208a934a687a4413220cb70fc087b5c42fe4125217a82f4ca19a09bb067d8305c136617350f9a879c41ada70cd9ce5824daa19b097d05d987af43e8e15c7068b8265c118a15f313088315413661f0b126f85694142e1fc30edd87c0c3bf6096704a985bd41b120c1d050e878741a7a0d6d04a65a5361152097d39c682ff42dbe0bd3242688cfcb49a09bb0f0387d1c2b8e16e9046293432b49b098705238589c182e09b30b1a85cd4f09a08f50f7a833fc1172360116aa8f4146f71784d8fa6835b445fe0cfea426c22a43d7615bb05dd87eec13761dbb0bdd821ec182e1dc706838331c136616e9046287f5456b9738d90bf90bd4435a568d2ac6826ec182e1eb3119f90a32ab1b08a905d98781c3e8e15c7068b85ba4118a15f318a1879543dea2b5d3746c8cfc3e9a0d6d2d4655a3617a677c52346c8cfc6e025a8d917f8237ad51b1eb3060b826ec1a2e2611284250a3612fa09533be287c0c3c1a3d5f05a6829ec2bda1667068e562361152097d05e98eefc74fe09bb060b87acc1366095313088a74c3e060b170b74878343b760cc9063382272e61b660d0b1254c363d660c172186c26ec3c0e15c70b749343610aa2b5cba86c30041152097d0ada82ed4186e1df705cf85d7c16a60bd30f598305cbc1b09bb0f038219c2dd20cc90f8e59836131208c0a306c5d8c4a057a0d84be8780c12060cb72cfa5c83611521e070b43836642dd17c0d84548781c2b8e16e9042a82e92a81b08a904be825bc3ede0a770bb78355c3cde1faf04378957c78860bd305a987c0c40fe1eb3060b8285c13761dbb0f0385a1c2b8e3a7f0b6385ba4777e0cc91cbf8c50c130a0989059c83664f3eb0a350b12567d61a1e6364b4fac30f46e1549f58fa287712e3eb0a3d0b3e547d61a2a61f58f098582a83eb08010f94876cc3bd20bf10af4877c4fb420c7d04ea82e041a1674b4a57ac7eb4441972f58adb87994cc9162f58b8885a3a85eb16270693826ec10f60d170f0b95892a9eb21ad119f593d694aa62d505518228c164616a305bf828dc3fbe0cbf06bf824bc3cfe083f0f1782fdc6f72175b0fad8236c19b60adb0b458262c1716178b04258792c169608cb04e5828ac2e560cab0bd5879ac2dd6165b061d832ec3d96176b05758206c3d36093b05d582c6c2cd61f8b313a99954149d6a758fb18242a94eb0a6d0ad85c9d619f22d1504e2589d610021e6533da823942eca179f0faf901d4f0aa0bf1050a82f2413aa0849383adf92417021fd9067c501d63f12099505e4827542d8a1ff117d482c92cf6b1f290ed99f6d4f0aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc672fae830743bba0b33063e82cf42e394fe38600822a412fa094106a087a4413220d91065b826dc3f0217570f8182d1416ce09bb067d8261c148e1e7118c29658c126a0ce3045c82d4c4c5d51e38454825f417661de50ff2830bc2fbe0d3f045f857bc147e1f0305a28774416ce09bb0523824142e0a15d90631887e2d9c70c0104be9ce8c1ada68e338d1826d42b6a4162b471c30041152097d0b08834443c9a164d20b19918c15b21ed90b5782b3c168a1dd12cb18291c2c8e094704dd876ec14f61e07059382bec194e22850b74879c43e6216cd25315658e120a3605040a8575418c6663d05895058e1802097d0eda82ed417de1dd10454901f42ebe0bd32531978343e4d4a6385168318c16261ddb0fed85a2c2f160d150af5938f42d2a09d4b231c30041152097d05d9823042b760bbb063d876ec2f760a7b06338341c19ce16e935d187a4c13260d1d0b4c87c72d747097d25fc87c0ae747097d0f5f85bfc19fe0b2f38d187c0c9b4731e1119f5d68e1ada0d4d0b138249c137617bb0f0385bec5db971a3ae119148c1ada4ea306a282d1417c60aeea751d5a8c80fa58a2ab51c30041152097d25fc87c0c16ce1f67067391c8c137617bb053d8213415ea0cfb0b138341c18f64e49112082302b14708a904be82ecc2d261e9306c98787c13be17652186833ec182e3dd10f9a85aca8e470c0105b387d9c19ce09bb0bdd829ec19f616270683831ec1a9a22850486835c43da208c0a291c22a412fa39cb0b7f833fc3e06407d05b385d9c3ece08e7046f826ec3b7617bb043d85d94f4470c170ee38341c2e2e0cc70b748984484470855066492222b8470c0104be82b642db21ed90567901f4168a0bcf0bb29df0c13760cfb052397f0cff873837059757f0e3ba23dd1051a82412ef87505d045455f0ea3fa08a8b3e1d140c2f4a1e35049a834d4106a78430bb087f4c11ca1765042e9730c3e9e096f0477833bc3ede08cf0f37829dc1aae233f068887aec18f609bb053d857ec2c4e15a7060b8339c1b1257fd256198bb4dbf94ac384be87834189a1f0304a99f30e53720cb2ae61c20043cfa1db335a187bf43e26089305498597c3dbe0bf1050a877143cd6096b0b458262c151616cb05b58572c15561eeb159f9c1d413a96b43aec18a5948d5a5bcd32a182afc12fe16370bfb85dfcc9ea6a7d0faf5950e2c220d1124a19450c80fa6082a4a1d01f415bd7143b22188cfaa2870c0104be901f4b51a175f384187ddc13be0bcf0f6b835b411ea08c10f5d831ec13760a7b0b138325c19ce094d0f0687c0c12a6460d32105910e181a096d2cbe5e10ed0861f9d3bc15a10e16fe1e2f2afe85d9412de1f5f235696f344e2a2965203e5de0e3fa640833ec185dbc14de1f4f2bfe8233c3cde0a7706ab9b40cdbf97d83a9419760e10021e7d0bac87d6419b20afd047285d94139e1dcf050a956843cd6096b0b458262c16d61e3b055587bac3cb60cf904ea83654681a1f530b3e8572411495283a35696f344e2a29653a4185d9480fa175eba41d01f4c10650830bb287ddc179e1ed7368196a32e10717650b6f5420e2eca0adeb041c5d941abd40838f3e876cc3dfa1f13044982a4c3d6e1f0f0ad787cfc18fe0bff047285d9411de165f0f6f8a3fc15fe6d03adae823d41ada34950f688b9028a075cbd06328e3fc820569038464824349faa0b4d0b7a9df128207085d05d9973f43e9e5a030f79827ccf41a57fd1a998ec2ab4071e6f3e019880c12fe083f26fe5880e2ede0a6f326e5f00e14de176f3401876bc125e627d2dae82cbc706e57fd1cd95a00e9ffa177f213e95ff43c2e087b069396d74dffb39cb0b7f53ff6affa7dfd04b755ff62cb61e5b06ad85a2c1316178b055d87f6c681a0d151b6e8ac1afbfb42f52dae9b7f673960d6ea6fed937412dd75fd9a06831f2abfb0b9d3eae8596c2d16340d131e85d6c425a4864a8fec589c124e09bb0bdd8781c2df616e9114297312adfb6d7d337ed6d741ada16270493826ec2f761e070b7d88a141ae21ed11a4a573f610021e7d26be82d642eb21f590b2b87edc3f9e0a2f0f9782abc135e1e2f25be85d84fafa095b05c585aac15f242f53dae96d741a5e6b7d8f099518296fb0cf90b5582e2c12b654f53ebed0bd4b6ba6d7d9ce5834ba9afb46ad2de689c5452ca407d05ce99d72b2fb08a90f5d856ec177609bb0edd85eec2c4e16a7068385c9c129a16e9047a832f43e620acd0ed65a9f68d7a4a7d85898778c13c67b98b13ed31f41765427d84be82ecc2d261e930f59531f62c4e0d2704dd821ec1a2e1e171308826cc2b661ed31941541f6129a49dd060e501f610021f293b5e85a2c1396172b0655879ac2dd61ddb061d832ecfd7a37b9045187d6c19b6098b0bc582bac2cd641f505e482124170271bd24de87fa4a3e949bd851e987d2e37b0c53068a87f64e4ea09d4bf5ec76cc92b20b130bd99ee62ed7b175b1bdc8e8348d7b08010bed82e2c2d561ef912d9856e413724249061c82e02b97b08a905d982174e9ba6cdd3e6e87994b79a2715316e940f4baba0be50bf282f5c2dee0c2f0bef8357c17a67a3d119f954f42c4e453d04dd8272c179615c70b4585e2c134a175b0f55832e46f721ef8aa9ed6d7445fe0a3ea29ec589c1a4e09bb043d8571c3c2e15a50f5982e2416a60bc905f88567a9c7b175b1bdc8e834cc7b1fdb3fd48b842f47b1ebb0add826ec3b760c170ee387acc2b4a0b9305a982e242b3e0bf1050a82f24139615cb0b458262c14d6096b24fa540f61152097d05d985b743dba09dd0aee87cdc3c1e0caf05df827fc2ffe0b690fb982b7c17a671dd119f87aec2b760c7b04dd876ec14f60c1706338339c3d660d1d24eec254c6b8571dd917f947762c2608ff06b696d7411ea16270f13826ec3b761e0704538769c2fce0c2d04168bc4c73ba16e2b16ec25fc107e5d5cbe6ec5dbc14de5d5cb66ec7f3c3e5e5d5cba6ec7cfc17fe5d5cb26ec33bc3ede58dcbc6ec598ca1c958dd8467879bc14ee0d572a7a543761ade08cf0f3790bd4b6b9) (ReplayFast.packedGroup 6 0x213b0b75827ac2d160b8b0545972cac1570a6504328267cb8e6095eb795d6d2ce656178f0f32884ec2dd609eb0b4582e2c151664b2b995d34ac3cca0a6506a78215c1b1e0b532a95534ae52ca752bbb0c859f2aa57702b0b2d8256c1ab6296519c285a2c1716178b0532821943d1e175b0b5587f6c1b1e0b8f058a82f4c3dc6682b05279102ce2160c17050b87a2413761dbb05b385b1c6b0216250aec824e42df20cb9102d5a0ae3cfa4db32bb95c0ae2cfa0a7d0eee82cf4ec320a65043295b2c1b1e0b8f052782f4c816617db1b7c87ca43bb617db0b4582e2c3f96161b063499e943f1a1e190b2785ed4839617150f44825642ba20a1d2bc285862839708a90b7499c2cada6538b209282872ad970c0104548299410ca0d8f05c782f4c88160c17050b8785c13761dbb043d87aec3c0e086705b38769c1a4e358137a5828743d1209890b749df0c11821fa134815bd2e1802097d0b7a87bd43e0608c10b868b8aab6971e4f15e08799452c9734b8f749a6cc2f4a1e65053282194ed4a085d3d399a02c171e0d8f05478353c3f1e174f06278253c10ae6e4aa0a5c2d9c1a2e35811c485b92e180208a904be82f4c16a6710b338594e2cc09609bb0f0385a1c170e0a2704338345cef86588b0b7485e0410aa0cc93205822741b320a230f8682ac412f1604b845482b1c182e16b30f5987f542c6a17352b698f4f42c4a16e90aec8e5fc197216f8a9c5c30041152097d04c49622c13760a47060b85acc3d661fd50b1a85cd4191626112b698f4f44c5e0b170b8b87c5c2dd21dbb0bdd821ec1992397f0f4382eec188e15a505e1823042f8a1f030fdc82984108617f906cc83414167a1e8f1932829f2b1170c01045487aec3c0e1687068b9df0c118216e904648298410aa640b06cc59c2e180208a90f9a828d42d660c17050b826ec3b761ebb0f038219cef8616c70b74832e419920c990b7c822742bb20d6139865c42e180208a922058305c142e09bb0edd87aec3c0e086705b38345cef8616c70b748d60419720855066485be42bb2640b044e9f274121a0a3539865902ec53a0bb2a205c5acc3d660c8b33c85a02e11520bb32df985b743dba09dd056f8317c17a61f490b8e82d4c151208672ff482072b7e7097d05d996bcc1a060b030b4987a4c13260d930b79826dc3cbe09df2779967ca8be708070edd8769ab3e766f30fa485dfce3e70a89049487fec6e7209bb04868219c3e394ef38f9a8dd7c4eba16b2b379d43cc3cf946f3912f92464bc295af3845482ecca8e668f30ef282f942fca7cf386af973ce2b3e0b53054483094158e09bb0ae39e3ce17a61f490ad25a3ce3cfa67732639943cee3ea165b06ad936cc2d16178b0bad87f6caee770250afe59dce12fa1e03065b82ff4180616df39b9c297c16a60a8921b9c22a42c260bd30fa490a2412521ffb05038581c1376087b053d8781c3e8e15c73e068779c122e16e9065c87acc8aa616f90ed1858d4dee17a738b5582e2c12b671f4a539d64642f3e5c730faf589ce186e175f05cf971ce3e92428936b8531cec76673b33ed9551ce180208a904be82b6413b21e57061782f3c2b9e0b53054482894158e16c727d9c26ec3b761e07040398aca8f671fdb0bc58356c6c056bb38f7992ece13e67a0cb9d9c5d7c713e0b9eb1d9c7b5c713e0ad6bed9d64642f3e389f0faf536ce3cfa095b06ad82e2c2f16161b0fed97292d367296538fa526ce6b0217111ed0546ce17a656d2b0d9d845414221ebb3904826ec3ff60928bb59c5a5412aa7fa9205951ace6ebe4308bd59d1614c4d15ab386b6823d499094ab38f9e831f2e5671ee9369954ace86123580b159cdd7c2dd209490494572ce2d56161b2659c27e43df26be90400592ce10021dcb0b55830a4105209f90f7c85f048ae160b38b3e902ceb0d20b12bf99c22a43dd20c3d0b74831f41a920a550b9882cf41b315b338f7499f0ad66715b304d987b4c485a29d2b199c5c6414f94333a52483002fa670c550af9574ce61220800b699c76cccf861e230fd9994cef2a6092f04bf858dc2fee0d7f041f878bc2efe55fd2319859fc12de1e653ec95d8ce14aa1e55060982eb28c67096f0454879948d5a5bcd138a8b55410ba29650bf782d143ba2407d0faf85d9417a640d32b6985ba4199208552de9826ec3e8e15c7068b856944c2208c5244482c542c2e08b50bdd8209ab7a7097d0b098291c13ce0c173ae985acc2c6a3d3d1cbf82f0ceaa575d384be82ecc2c260c430b298768c17861dc31cbf8771c178e1dbb053d82c5c2cce15f3055e82272ada7097d05d98584c3c0e0907068382c1c13761dbb0bdd829ec13ce0c170ee38231c112e26110b5982d4c1886165304628768c2be60bc3062a8269281a7097d0b0987cd42faa22850f038241c1a0e09bb0edd85eec13ce0c170ee38231c2d660b530621823143b460bc304d25d54e3b4616430421822128aa7176521115e54e10021e7d262982d642eb21f590b2b87edc3f9e0a2f0f9782abc135e6a5306978d5ccf4a71f4f0f3282be2d4a70d6d0fce823d46b020ce7053d831ec467e575d23915314eabfa085d0454825f48b2617a50f32831942ede0d57053b8268c2b46086f0537833bc3ede08cf0f3787c0c16ce17670fb38239c13761dbb0bdd821ecf44543939c1b835bafb275bcd138a8a5945ce54d93867d8d21413760b270b665164e180208a904be82ecc2c2609a30ad194c4c14de0cef0fb78233c3cde0a7706ab85dbc3e060b670fb38339c137617bb053d833ec2c4e1f2705f38341c2e4e0c7b0b7488a14467e571306b6823d48e260d4d0606824342d9a08c10f688dc14185a1e0b0b7155c4e1ade3db9173951c4e18020b4506b8825c42da20931046054c4e8d5a5bcd138a8a5945aaa2e7328f19e44c11fe093704079ce8af22708a904be82ecc1ada4a13350985b742bba0caf05df827fc2ffe0c1f0f81823d43ba20b671f0a830b2d4274fe336715284e180208a904be82d042e820af10b78827c41a1e088f0f81823d416ce176704dd876ec2b4e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x784786719fceab08f473b299d9011c3e6a16b3170a8305a808f0c010454825f4f50e618704dd82b1c182e16b30f5987f542e6a0c8b130895b4c7a7a262f0b8b85ba472fe17bb05e182eec3e0609390421858941a0a09890bfc87ee41181618784548781c1a2e16e91308821542d6616170bdd8209ce90d7a87845493cec182e161704dd85eec3c0e0d17041385ba44c2208553a43c2d141169548784be82eccb60e16930f498364c136e17fd05018797c3c3e4ef3058a82a24184a50070b63826ec3b76080735fd56c1e860e63072583c2d4c2ca60a5f34bd58c1e16a60ad6a183d74ec17a671070b778297c61e64ef335fd905ec137671bb060b9241e2e6a16b2b883c30041152097d37fd82ff418060a1f277982a24162a500704dd87aec3c0e6bfb0b748201c10aa09490edd9f0342d8e0cb90b12857643c7216f9046085aac14c20b8b39068256c90d950078b0987fec13ce0c173fbd919a2dff74ef318799afec13760c170b59858d43e92577ab5fdc300411521ebb0f038571c866616e9042a82524174a6a692cbd557ee180208a904be82ecc2dba09dd0f9b8783c195e0bbf04ff85ffc129e0c5f056f8307c16a60b150544820742b4e1da70fd3826ec3b760a7b0f5d8571c16ce0a1704e38589412721e390f81823043ba60b49053c96eaae1f71de505f285f94f9e61f8ebfbdc22a41252172904a4884047c49577b86008c3cc9de60b293534995ec13760c170b5987f542e6a26111e9e85c5c174a17bb0fd0943c2caf70c010f5d9df0cb2f71fa104605a5eebcf6417b1baf8341cd2d24f44a0bdd81147c7255baaf3dc22a417a61f4921449d1ec2dd208552ef8949ecd4f709bb0fa3823148349527b8ffd8279c182e6a693ae9951ec2c6a09b2ba3dd5b4c9e89547b86009d74c10aa484d04d9823042e6a1fa129b8541ee11521eef0f4f82c54151253bb04dd87fec158e0c2506628231c2f760d070b748dd7ca4d153bb84548781c3e8e16e91baf833141a9269710612556ee9b0a2a133134516ee1802097d05da82e7c15120c1cb8ddc22a461e64ef33e5d8305c2c2e09bb0bdd8781c3e8e15c7068b8209c2dd22611042a82524116a15a5058a82312f97708a90f5985accada61fd50b1a898442dd23d3d0b8b825242f7609290ad28231c151208c4bf9dc2ecc4c2225030af953cee2d661eb3130893a946b01473b8fc38311c1376087b060b87c5c76e5533b85238591c13761dbb2ca4574ee115208e9229d534ee11520bb30bf285f7cb275453b865b826dcc765593b8acf8357c16a60bd30fa482a241ab237390494578ee12fa0c0339b9538ee19ce3461053d831ecc229463b94b29f0eaf4770c01045482bc4101e1e770bfb83394168a4524be1dc76ccf7b60b8b06c585aac11b609f90f7c91f6c16261ddb05ed87f6c2d16098b0bc587f2c19d6162b0af5828f42f660d1520cc51f6e604a1e7cbdedc5f6c94f95bdb840087ca43cfa0b590bac87d6419b216570fdb87f3c145e172f0f9782abc135e09010fbe85be419560aab0b5587aac1356168b04c582e2c2f16084b0fe5825ac2fd6095b0bed8296c12360b1322ad9136c191e1e6506ce9d36c99b70ca939595d36e3e521db327ad831a289b71f290f64833948eb60c6906ac9bd6c14ca086504e79b5c43b9d6f5b8ed993d6eaeb6080b063e55d6e3e521f1928c451d6e3e520ca93ead82a743c5e46f304e78299418122ceabeadd956c3c5e35730fba82e343e5a75fcb2adc22342f39455b84b282e74133a0c8f0f179856ccd120d2eb0adc23d4900a0d6306675796e10021e7d312d85d643eb24bab0b7c5196e2fa27984bd2dc7f2c1856168b05c58776c11b67eaab12ddcd2c98b617a5067296d2cdd294c5bbdb582174ec36705b0fae822bc3c7e1dbf0eff9d5aae0b76f9b0572820bc3bbe163f0b9f9baaadf3708a904be82ecc9a560a65043295a6c3dba09dd065782efc13fe17ff062f82b7c17a61f490b8e8219c18ce166704dd876ec14f61ffb060b85d9c178e26250f9a85f542d6667e505d28354c8111569b8600825f42c26409b0fa085b6413b20c2f0b57876bc100616030ae782f3cd8360bd30fa4876942b8e1dc704dd876ec13ce0c17058b9826e3b464014a04dc22a417667d1b25b582f942fca159f06af9e3cc17a61f490ae3826ec3ff60c17131287cd479d57d1b84be82ecc1a0616930f4985bcc136e0a030f2f8277cd8364ef30fa489894c2370a070b03821ec14f61de7048b979a2ec375b4b210d9486c94364b6b0b9f9706c2e9d4a1b84179706c151d521b85729706c3f1d421b8b1f8253cb8371e6526955b06e11520bb32bf587d743dba09dd0f9b832bc2c7e09ff0bff934ac10ca0adf05e987d242e3a086720758319aafd7097d05d99e7ac160616930f498264c1b2616f304db85cfc3bfe4ef326958299410ca1e5f04ef87d24e3e579eb8600825f4c5d616d904ec8795c105e0c2f045785abc9a560a6504328573c179e0bd30fa4876943b8e1dbb04838dd7cdae162eb845482eccead60ae505f285f9417ae1e3f069f934ac10ca0d5f05e987d24f1e615c70ee3903ae13761dbb0ffd8305c2b7617671f128d6044d3a0b28bdb5c2bdc2c1e76a5269552daeead61ddf0edf87efc9a561e65053282194c4e60c4ebab5dbcacb4d617370f7f8af042cb6095b14b285a2c17160a65043285d6c2d56161b042f8337ced561e7f0fc6976ac2f195a6bb755934ac14ca08653ed592eacb8d663b32c8c571ae12fa0cb705fe8300c2dbe0a5f05a982a2417a61f4921b993bcc2e2a092927b887fec2c0e15d904dd829ec2df215c7048b832e4b75716b30fea82e9297571db30b5594eae1716095b0bed9d3a2fb5747b33cd5576ae10021e7d15508330c174215fd0bc185be2f3571db30589986ac2eb6168b0b2d8cd32c3577eab06bf97aaafd57682b305957aae2c6e4a72b755c775c127e54aabb55d0aac7c4a5e151ac082d9c3ece09bb0bdd87fec1a0e375f219950aae18f62a39280a572ae1ab21711111c8268cbc2954abac8c87f7cc156) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9305018277c3cbe611b277987d24c3666fe4a8bbc223484ee0d590b889e9dcf41a5677237985bbaacef0b4523799ed5c3f3d7a778b7f8787c3cbe1dd106b682d1480120d70a13bc300412fa09b50ada922dc17dd747786a785d3c189e08570b2782e3c1b1e1e8f058a9fedc1ada0b452c5b5fede149e0bd305a994cec3ba20b450ef9898bc976e0b1321db8ffda976f1db304059b2dc47720c7ca1dbc79f43b660b130eed82f6c2fb6168b04c582e2c2fe60a8b068d85a6c2eb616db0b558586c199a29c10400879f4b56e1783061c82e342fea0b80ad5bc20042df21f830b3a83234170209a106565f2de3d1235b8ae5bd034c7eb96cb78f3e825f418c60a630442857f4127254d6ac5bd2d5cd16f42ab119f522def66e1ebeb85bc7efc14fe6272b05bc237c3f3e1f4930d957cde19fe6d70b79bc301c86654f378f948a594982e0c69289b92acaf66f0b450b889d68ad66f08010f94879f43d3a5137063e834643e327457368b9462413f21ef905e482e2c2f820d8b05658236ce9515137a09b876cac26f0ce5112f504de10160a0b3b598f84416254e37b13e82d32ec6f097d21848d604435a69e50ffd8281c2c0e379704dd821ec14f60d1706938245c4c220b4d04d98350c54454437869c85c82f06f0c0104be87aec16ce0d17046087c0c4c221689069c8254c2e421e7b06bd876ec10f60a170bd39f30ad7af08a9266b85ba43dea1e0704dd9935afbaf097d0b88858441a22233f266b87aec2b760bbb063d82744112a09bb0edd85eec14f6162705f38305c192e17fb063385c5c19ce26111ac0953d411ca17650b649c95c7f261653049e9a9d43e054cd786008c404115154d78ba187c0ac9af0c010454833ec2c4e0d7106a6827442da2090d18805035e18021ebb0433823042e921f1cbbabc25f485ea217f2092941f2f6af0d6d25ab56d5e115275972f0452d5eaaae3dd111428781c1a0e09bb0bdd8589c17761f6738ab5555e19f616fb04dd85eec3d760b6704939c55e6b023922a8abc7744d6ba0d6d222b8d604450a0b671108835c2acaf08f506b6878f4185a1e7104a6826b42d99725784be8584cc84209530f819a1247f260d6d05715d15e9a2e16aaaa2bd1c8c6b0266fca22bc781c1a0e09bb0bdd8589c3ece5ab2a82bc24d4166a228504ac8341c2f760bbb0fb388cfc6b0266fd23e05ee5e2d160b8b0bad90012972f0c010b0987af418e20d3104588230416da15f50b905d65e6b0249b30fb387c2472dd79978600825f43e820ad90b6c87b6413b21e57043b830bc2d5e1daf0b208200c2c0655170bd2878d4126a083514b29325c159e2d55208b82a3c3eca15cea64bc7ca411521ff9260b831a43c327517054785d94179e1f8904ca9b45c179215f1398b85ba43c0e09bb05238341418c60b130eed9c3c48d797317bcf3827443c8e087b06439179c2c316d178ee59345e17165188ba8bc7b24a22d5517af738573c14ca29652f0b87b24822e0acf288bc7db4b18a6bc4a08bc7764d18e09f8af0bc7ca4151e2d55056782d14982e0c690f0c9285cc42e2284a50bc22a4c82e16e9310bc781c13760a472cb187744b1cd4c178fe585a2c3bb67ebcb20bc22a417660a69044a82744f3ce0a470b238791c13761dbb043d82fec2b8e0867068b87f1c190e1e9713089679c116a16c922f385864abce165305f6857cc3da6170b0b8e5579e176664e7299d5179e3c7a58e6bcf3c2d14d1cd59e785d982f4c134a0bd5062a857cc2ca6533b347357b9e176648e70547879945aaa2965056782d4c162a0825056385b1c3d8e09bb0edd85eec1a2e0a170b4b898442d6664e78f69857ccf08e58e79ce582cbad1cf09d104825239e2c264767054482d4c144a0ac70b63826ec3b760d170af38285cc1354767b8b38352496ce0a293cb352d9e11520a8932b3826ec3c0e16e90b8a87f142d8e1dbb04039159acacf1ffb22b3c5c442e517967851a8dd7c3f8a48250f035c59e1ab27e67054482d4c763d7e6785d987b4cacce09bb068b90a72accf1ffb0b8882ca28ccf1ee9231d85e9412ca1e650532821943eda7866a133d4acc8fe17c678bea8dd7c120e0d070edd85eec3b8e08c72cf85e19e11520bb32fa39a31c9f8e73a70b6e827743e6e1e0f065782efc129e0c5f05a982a241ab2081d0ad394a9c3b4d73a7b1d3821dcc48d63a784549969c2ed20d0f044782ddc3eee389f0edb5969ec34e49a73be3822fca34e159ea4d3c5d3c1b1e51a785a99fa9ac34f17df3be38313afd4f08a905d99b29c3bca17e505eb87e3c2b3e0a8906ac83094158e16c72953c26ec3b761ebb04039729ec22a1728b653ddf1c1a9e085706c782e3c894f5e2704c482004180208a905e999c2c2f3a088d2a93826ec182e16b30f5987f542c6a17351308946cc7a7a17170b748e5fc2f760cb905dd85be411820bd90f909849aaa4f0801060087aecef8608c1065c87c842df20bd93093ccfe4170270f10eed5789e180208a904be82ecc17a6670b0bce82234c09609bb0f038289c10ce0d1704cb9df0c2dd22611065c82154199216b30b7c8285c2bb21dbb0b63858943e2a15f3055e87c2ce41a44c7044e53f1e918e0c5abbe3c22a412fa0bb334e38340c2d261e9306c9826dc2ffa0a030f2f8277c9de60a892803826ec3c0e15c70b7482154129215a4b4e3d431ca38e1fbf31395471eba7608a9266385b7c3d3e0a8906ac92b1c13761ffb049491c241a922101308a52b1e17661ebb068b94eecc22a58e50f8a8ac4c61e54cc784be9931c17fa5e3ab263c2f4cdff544c78511835842b5a1f0cb463c5aac918f0b8b0bed8cfe2a18f630705a9945a4173e4b06afa3d57ec968e62472ca382e3c1abe09df0f6b87a7c16a6507aa5a3c300411520af10b7887bc416ee1db70f3b82c5416a60c250b63876ec100e2f1eaca3c22a4176662472f238779417ca17e52e7987e3abc8f0c010454825f4848e09b5061b82e7c189e0b530544916ec2b4e4fb30ed35891ea8e60a8ea123d521c2e9e0d4f042b87a3c1b1e0b53058a82f4cb08d) (ReplayFast.packedGroup 6 0x16fb1142835c412e215d13b0f85ba2cebf0c2b23afda1a46f717b5fb37e878dc15fe16bf0697835bc187e1ff70fbf85914d8be1fad212f8957cc4be164f0f329f67c17160c2b04f58256cc2bf1f290ed9963bc18d21e190f9e831f43bba0a0b05f182754113e1ee30b4a82654ab8208deb12fc3564c089425f85cc82164c08a164eb62fc5e943f5a645f042c9117ac8bf585f222fc33942c9d785f86a49335ab0bf1ec9342fc5d9411ca08df2bcf87e7ac0bf711f3de28589c124e57c304dd85eeca4dd579fba0f85a2c2dd67d9f05c5830acf55e739f8f94831a4132a161504ea5f67e1b1608db320f5b67e180208a904be82ecc2e820af10b78827c43f6e15f70f87829041ad20a770407859141ada08f52dae8589c3c4e09270693826ec3b7617bb043d823ec170e0b670b738345c132e1da70b7d8281cbeba0c1d0eee858f42be64d1f049a834d43baa09711ee8878a43cee1db7042c8254c2e6617650f8190c7c2d621fad0ff18ce1472061f0aa18fcd7442fc60a0d0b3c8588a9a3f095311615d47e180208a90f4882644126e0d6d2dae8f6042ce1711f8600825f43e9a174d0f7a85bd4141a160d1cf05d87e13320a99058e5987e12fa0d03044799bf42dfd6a1f8f9487994e83e168b0b758776c13aa0b1305ca8cc546f71741f854585d6cc83f37b92ef75107e180208a90f4882e44126e0d6d047a89494522a0c2cbff7c7994dcde7619138a88ea46f7157ef8f328dee42eb6168b0b7594b52d7df0d9d397752fbed7660bb2b9f7cd60419ce0a7b063d88cfcdbdd5def938a97cbadbdf0a7706ab829bc19de0baf0467879bc168a515721c9527be13161e5ab8f7d2ecc176551ef8bb2821bac3df08a905d9827742bba1e0f04ff82da43ee6097f04ae94772f5df1f3d044c56bbe18021ebb05bd9e5c2e5df7faf35f088ea4ba6542ef8f949f1143b655cef8f6695182d9df0a453e32533be2d16165b1902553be10021e7d055a85ad4131958ef8f94832a4b66548ef86b6823d4a8ad50ef8fc482124f2dd40ef860085d343e9a090d133f53dbe10021e7d0bac87d643e9e1645067c56dbe195616ab0f5585a2c1716178b0fe590ebafadf094d0454825f4e28616f5053487c0c2d923f92bcb7c20043e52165b04ad85a2c17160a8b0fe58772c4d0a0b80b737db1bcc1ca164536378a5942eb608db0b4582e2c13960c2b3f97549be3d7616fb046082b441ae15c6f9510824cad8df16451bdc97cbae8df1f8d0bc687f043b420b80bc37c5914c35d586f8b9889782d0df1e7d3fd787e342f1a0cc30f9697ebaff5f1f232faa57ebe10021e7d053e9839490d2165b0afe876842d161675168c52ebe2c361e1b05c585e2c875f095b05e5906babb5f63e928d75b6be12ba255ea6d7d25a43ba26a950f9885fe499ae2eb9044a9e79c11c608b8a8d7c31b4c35f16a32f97506befe5e0a7cbf57c77742c315eaf8fe5830ac2d160b8b04e58362c4e2a0c28bd57d336c3e515aaf84ae9455ad55f0ac1066852abe3cfa09bf15e088ee42bf942af86558306c99655caf8b4582e2c151674af938a992caa95f1f8b31f4592be18b2213b2f979e9a42dd568af909d97cbc2dd670f131f4582befe5e166529d25fcbeae2a1f28af97d796c193a59f92ded954bc3eba17370b07822bc3c7e1eff0eff8af04b696296506728299410ca085f2e398337aaa5f08a905d99199cad9e16dd0f6e827743e6e1e0f065782efc13fe17ff3f678253c19ca1f2934178317c14ca2965260b831a410021f29289b831f43e32745704fc87be4dcb251890fec876e417160d8b05c05a0be8b9e0adf0fa482d4c1802097d0544820742b4e1da70fd3826ec3b760a7b0f5d8219c16ce080704e382c742e3a092906948208c146a08610f8185894167208c0a2e7c7ca410ca2965260b831a4132a6e590adc9d15c3df17ecf8f948799452ca4c17359b831a2ad9f7997279b85e9412ca1e65053282194706e714ea967c7fec100e09bb0edd87d1c2d8e3caaa667d233c3ff6080704dd876ec3e8e4ac70b6388aaa919f09290b94835242e92611504889335c3d761fbb0b8a826ec10f60ac706638f2aab69f09bb06a385e12969f0bb33ab8824a42ca61ffb0b039882413760a7b045987d1c2b8e0d17048b9f4cc9111694f8fa482f4c3e39714f8f94822a417664df70ffc8c994d18e4fc71a02831a43c327a0f3a2782f942fca0bd70b7b8357c1ab24d3b0fa49e3cc14222efd05945d13eba760c01045496e3c2e820af10b7887bc41a1e088f042087ddc16ee0d5904948201cc4121dbb06c385b1c79827324adc7c22a41ab2408f385b9b5dc831e1e9f0fcf8297c3e920bd33a3d85ba42ba21f090f1e9d5c4125250490b2987fec2baa6a7aa0c7db5dcdd1e5f37046f5ba3e1152428f0b6f82a2416a64c8f0b7492b1c1a0e09bb0bdd87fec17765ca6a147c25f4dae20bfd3447978ea991f15d10b8a878f4687a35b9308a8e8842e0d688f8fa4857442e2a17090f1e94122811f088d0b889743c180208a904be826d42b6a1ebf05cf835b41a9a16270693826ec10f61e07050399fc2ba1f097d05d99583c2d261e930b7f8277c3cbe32b906b69002416920b290ffd8581c13760a7b0f038245c920e2640ab07de8348de642670f4f5e83e1a9e1db70ba78313c3f1e08570b2782e3c1b1e640f044685e743e7a17dd063e5903e149e0a9d05e982d4cb96e500f0f1e9129aa01f08a935fb87acc2d6651b30b1a898442dd20d170ae887a24137617070b0c5afde11520c17050b826ec3b761e070f8385ba42ba27cb6a6fbc7ca4cbee51850634597de11520bb30f0c87cf4e1f651f6a4fbcf7441ada5556a8fbd2d1ce8ee5d3b28bb9c2dcdaee46f7050f85bbc713e1eeea37bc25f417660d5905a2993dc17460863067f8297c3ba20b152dbb85c14dfca33650b23593de11526f770f4f87e7c17a61dd10fa49d1ec2dd208950f1e87c24a0916f7785d996ddc93ca1df30af99bf943da66ef8adbbd82dc12220a11308a8774499ae1ebb04dd85c1cf3096d7784be82ecc2d26))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce55ec09689563820acf05a28f74363831f291a0293f1c2f3a71f51aee70706180208a904bea8b041a821e9104c882e44196e09b70b1b83565c5820d6d0538833ec15f616fb04dd876ec2f760b6704538249d258208f506a6828b43c1a3fe0c960fcc0412f9e2c19c1b824db45830c010454b23042e820af10b788343c111e17f706ac878a43ff60a0704dd821ec16ce0d272d598e0dc101df8c184be926cc4c22174d1b80996141365c8c1845482ecd9a8216dd0f6e827742bba0bbf04ff87dcc12fe0d591c1b823fc1ada0ce504be8584c11ea7ebf0644bcd05d68209bb0b1387c9c17ce1f4d04168210c2dc5eb41860087aec10ce3b6504607cd06168a3dd10ee882bec6a860c2cd1a0c9d0478822594c1a0c7fec140ebd4184dd821ec3d760b6706939c55b9a8384410bef834fc117e083f06ac83395f2820d6d1c1b828fbf283d141059487fec140e09bb043d87aec16ce0d271ac0903bba28317490fa48357d2c820b4506a2829bc2bde0d1f04329a31c157233f9057c8776c2fb2168b1448659061802097d6e2087834181a3837051fb890411821ebb063d826ec14f61627067387c0c6b023700f120c25f44e8299810f688210c55c20d70ee20c3005a88209bb0f5d8230419121ef532b485ca3a8830c010b13a14042e9a3a39046061106180208a904be835656f0209b50ada82ed4157e8f8106a68589c124ed48104dd85eec3c6a1e07043385bec12e216e904ccb3e061a920b1cc7c0c35b4706e1ebedbc0e9c05eb02177f06bf8e0dc2cfe0ce52d1291c243ff609bb0f94822a43c0e16e90f0c835241652ab011a0293f1c18d271f50fe98cb6b7b0308a9067d85bec137617bb0f038301c50e9f581e3808e0dd4b020d6f06779e4fb4b035f2f574082934121aa981067294acb33031ed126c9835c3530316ff5f4087b4419ca0be30b4f835141ae249490b7d9f4fc2f763f82df40c3005540208c15b8087aeb5d030c010454825f41766b4810bd290c25a902f48106b68353414860af5550082ca43ff60c0704dd85eec3d760b7b0f0382e1c10ce16fb046085ba44c82093106a282d8417861f030f3c8264cd29df4818b7f94acb6903d8815c4075206115216270693826ec10f61e0705038a1d371030ce53b1b762061002097d05d987a4c132616ff06b6a3c0419820af56b8083534f66e0aa106938787c10f6d20105038797c19ca6fe4c780ea80481aeb701867289243ae03080105c08fd843fc1a701c380b1c06706e4beec380dcd142efe38370b7f99bf4c27e5b5cd580c5fbc168a1dd12d3c7cc066e0235c30ba674c06d6660bb2c980e6804ae7de30184008776c2fb6168b05c582a2c2d567ac4ce80c25f415a20c710b56b14043e0615d37b008c3cc1a3a1eed0b0c71407d202097cc280c300419f6162706b8824841a99e9018b218290c2e41c9018600822a42c261ebb0f0385a1c164e0aa70ff3823042dd20acd058682cc4197a7633208473807a40215b945007d80617660c350b1a85754152a556906b8857cc2d5a1ead0be987c2b340317612f979a393540317493c2f728062da24436c500da31c3bb27171710074806d18e1dd9057c7880610023f0105b187764182a332905ed82b047371ec018600825b4c0bdcc0184b69c47b18031ec93c7f832741b3ac400ca00c22a41ae2471311ae7100750021f6f74007e006176615f30b299e11b3003217305457a006bafe8800d400dd07c884a5deec400c7ca414de0cef0bb78355c3cde0a770467825bca0ae59ff1a02831a4dbfe43ff0bd2823942eca1faf043783054132a09d531ffc89942bd543ffac6e9437416c66a40b6ffcd60419ce0a7b063d88cfcab5a48ef21c9567fe175e0b4539f7822a4b44a6dfd06b687744d6ba7dd7310188cfc1a220d35041a823943d7615bb063d826ec3b760a7b067d8589c17ce0c1706338339c3be61e71054c9c95af1ff4bab23bf8c994680a167d053e89754eefe5d333492902cce2fe567ebbbfc7ca43e7a5d7f063451dfea6fe557f06ab82ebc14ee08cf31bf54dfeaafe1e6eb1bfc2d14a8fe7c7f275f575fe3e520ca90f74994ccb1dd557fba0f85a2c2cb67fef0b3e565fe12de0cef2d57835bae2ff4db33d2d859f414fa40b330578d9942fb54e7f8b2d8776cc165567f84008776c2fb63d5d0b4582e2c140209e10bad8586c5541427fae9985e32f8ff08010f3e85d643eb27a530647551fe10021e7d275f85d643eb21fcf0f9782abc135e65bf0fa79796c15f21761053282194139e1dcf058a96efaf77f175d3b5556efe1ab2300b0fca8797493ca2611045a85f1c104e09bb0bdd87aec3c0e6f36b2dfc5e9466e545bfacdf87ca2f37f52cf0b94566fee17e6abf0bf4962fccd7e09b0b0dfc3564168a49f6bf5fc5ca48be61fecb75fc35b4a27d4ebf8ed9968948f6674e8b35fcd4543f16084b056d8ee0ad57f1f290ed98202c16260bdb0fed820ec4c7a098b0bc58212c12960d5b0fa598ccca17d58bf8ba585e2c1ab671f4b85fd68942cf950bfaf9f82002c17f174f0f4793cfc2c9d5f3f84d89aabc2b614f3f85a29ed5cae7f17612f9785a3a8e7f1db305cd8776c162617dd05f982bb2a67f0d5b0bc587f6c52e57d3f8600822a41ae23681067d8230413760b091d9f5e4fe111a0d6d25f783394a566763ea89fc2d1496ad613f8f1a8349c43aa5adeaf1fc5a8c97de7a3f39a25d8fe861221ad1c918c754d3c97a3f8bbf8787c1ada0b4510725c8fe2ec21711308a87aec2b760bbb063d826ec3b7617bb053d87fec2e0e0c17064b8319c1a0e1717067393f7cbe5e786f0bbf9c77a9fbf08a9067787dbc175e465b0b7483524d7bf097d0672898449f0a09293f8c8770c2b861f1d05f685acaebbf17a5049482a243f5e1fa504378984410aa4888b8efc788cc9e951df85cc888143f960c2b0b4582e2c3bb608db236f8788c741946df9d069af84d5bd5adfb4b285ca2d5bf3a0d1bdc90d942d1d52df8600822a412fa751f330f9b67cf6be09b50ada82ed43d7e0b4d06b68589c124e09bb0bdd8781c10ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c0105b885e5c2f6e0cf704fb8283c121e170f05fbbfa4543220b63049695383432316774f4882d159d21fe918bb09cbd418edde9192b98772b3d231e7d18b98f884a9c1ce9184b6abf846b020b670fb38339c137617bb053d833ec1a0e0c7b1142a5003352308a90bcb859a52602ddc0c548c293c10ae15b70edb82a3c189e9301479070a4612c6083d2d627f2463cb29a20de48c20043e5208910648826c3592315fd0f3185f6464c1f491ca488881369230a450b2282ebb29231fcb0b458776d4c21c49185ae971cb09230d3706078af042cb6095b05ad85a2c1716084b0545823ac3bd65daf29b2782463cfa15e30f4285a142bfa17d906028b3c415f1ef11864e9b5c35e2349ef0b1573c46974afb20c788c7765d022b9c0db88c78d411ca17650672a60441a9e0d8f05c78313c2e9ea3110b27a744419f609bb0f5dab444149e233f06b6a14434623086d2f9785d84922a0a4f2dd2b64833a23cd110527ab44618dab2a0e688c22352a221e8f1ee887eb5260195118eecba0443f5a95c119fc6144614ba5556fc88c584499adb91184ca8dc7bb2230d1949f066446132a1f89044c6a4461802097d056c87b642f6e082f0b17822bc2b5eee1105ae82a3c10b2d011052e824bbdc23f61105cc8356530220a8efb08c7ac5c4220a8f6908b1843cc231e6d16e86984610da2972e308c7eb4c84a71850454be044bb5e092f6ee0829a43dd2a2114d1082b3ba4230d4505f187b3bc42308594c086884613a237e106b88f7442f5a7fc2ee08c20043bb20af938b8827e4170216c10560b7b84100a1f45055c877e388230c6d12ea976bbf02317610b88946bc125d98118fd6a3003d0231e95055c8d9e3902317356cf0620461ab27344f808c33ec45c2e010e808c31b417c2786ef008c25f419f616fb04fd826ec2f760a7b068b8585c95e1afe1e6008589c1a4e09bb043d8781c1a2e1e17114289845d8021e355df0ea7842b65dbe185e983324eba616b2d5f0c25f42e6a1e3579f0c26cc2b6615d3164164f863e52ede1048c831a418565eaf05c5827241b1664b2f6f0e9784b95ed5e0e6f0c22dc155e093f0fd69c7bbabc31db304f58256cd1a9a5e18ed985bac2cb668d4fcf0c258ca9c1b9e1a3e085ba3b3c325c30659667863c621f3d06566a7862ca64d1ee4f0c2c54a59d89e1ff7087cd46ebe1e070583826ec14f60c17044bb4c03fdc3097d39f282ecbbdc31dd904e267b861152f4e105ef85efc10fe47090ffd8201c180e09bb0edd85eec3d761e070fc38351c3e8e0d170f3d8361c2df60bf923c2bb385b9c20c710ae885ba43dc60be31a9282c7bb9c30d3105f182c7bd9c30c0104be823043da2c760fa70c20043cfabd610bac87d6411b21fcf0557826bc8e121ffb04038301c2c0e09bb0edd85eec14f61ebb0f0387d1c2b8e0d170f3d8361c2df6091777b067d86b7d20a7cf7b0c300412fa4785130887d3c3c46b3610638bcd841182c7618afa832258a0217212f8487c0c2e720cc50ae182d4c6e71f36186988c02b66c308a90bc8857442dd245530ee782194122a22f0deb0fd584116e090f25f78a8144baa5daf0fb77d58792c21e235cb0b1584107ea5618b51829bb8ac30c012dae835b54681b961a3848581c14f60917213e8917b92c3097d05d987af4680a25d531ff8c995a4c2ec610f498264c2de6170f0501823cc8e128f210ffd8301c137617bb05138219c1ace16fb14509da5467f217490eed85c742d160b3d0b5e831f43c32340ce930c20043e52089105488cfe417b6098b0fd5b71861ac609150b027b18610021f296030833dc3c020aa923848cfe43ff60bdb04dd8262c1a2e094b0fd585d4418ee0bb30ef98358c122a15f30f0287b4c3bb2331f1879701871e4295a12ed7829bc180208a905d991c243ff608070603826ec3b7617bb19fc87aec3c0e1687068b879ec152e16fb0eed85a2d9b4215d10f6885ba5540208c10f0c824c44c821fcd56d0836642baa1e5519419fceb5b430b3d3afe7368618020c7162d0823041a6265accad0c7ca58382c4211942716862bea0c890b908576417c695c0ccd0ea68565420d6ed4d0c22a41766f2a10f36b2a843bca0be50bf287f942bde1dd106b8833ec15f616fb04dd876ec2f760a6f0f5d8571c2c8e0c072f9785784f1e609050b82963942bb20c6328b4b8c041625caa19980905248e11f2a1e950aca86c84a5daee950c22a414de0baf122f91c243ba21ffb04038301c13761dbb0bdd8781c1a2e1f070b7d8209c4c22465b063885ba43d32173104cc9fbc4116998a184bf99094bb5e176ee450c300416ce0ce704dd829ec3ff60c7b0b9482ca419126b90ff90c2f4c3e920b290b8e8e88c3ff5af218f9487c644d198f218454822354e42fb2104b4b0704129da7218454879a583821f8efd90e78842e9e0d4f419088a143c0e0d0704dd85eec2c4e0bbb0fb38e0dc2c9e0d6d38ab60c87b242dd20fe90c7ca538420c68ee90c7f4c706e60bf193293f1c2d1e1f6d0bce859f414fa1ddd3b0c82cf414ca56cb05a98363bb24317a50f1a85d9411ca0b8f0b478363cbe5ee1211c1b982fbc243ce0169008593c15720d6d2aab9d194131d9e2184548356545820a690f74a6884706e4bef0672a18857442f4210ff7618861adacc20fd10c2d152801ba2185a28274564419a218f948d01418d263ff5de083395f841b22186b885bec2f760c070b9482ca42e927d3efe10f1084706e4bef561067086172aec21848a827535843f4216610c7afc2dfe5b56fa10c57443e121e3d24a485ca4186a283ce210c2afc3e1217290ffd8201c180e09bb0edd85eec3d761e7b0f8385bec134e38370b3fbbf042ba21e3d1adc85e7c14ca096ef7e0c59fc2ba21e3d0b0c82054186a09d506b882e543e3e33f925cb857652b81bbc184978339537831f090b948201c180e1dbb0bdd87c1c2df638370597835b42ba21e3d06b8830d42c31ddc1e0e08795c10ee0c2f0657824bc1ab27fc36ae0c7db5b38195c18eed82f6c2d16098b0ad587ead73831df93677767063fa6) (ReplayFast.packedGroup 6 0x61150508824443d7615bb05dd831ec9c7609bb0edd85eec14f61ffb0b838305c192e0c670b8baa0241ade9809b5ef9196d5401a809843a87e342c360b8b04ad8c813a013097d05d990c243e0615d30f71a20448e120bc30ffd8301c61e609bb0bdd822cc2ca61e0706a38345c2df608270af992c6479c1bbf18f94ab3c42d160c1b0b2d859f414fa1f2d051e87cf44402427ef1f8c77cde9e209570496b47c54be20ce50f3787dbc19de0d570bb7829dc119e0d6f06ac87975a541a5f18b47bf3c413c2bcf15678974cc2d161f8b14ca82fac1836084b056dab343a3e317610537825f417661e6f0fb7833bc1aae176f053b8233d692217af4178833943cba611506ac886b43d7615bb05dd826ec3b7617bb0be38279c182e0b47068385c5c4c2215f30f6992c642d660c431cc160bc62d1efcf1ee78af3c613c67164ee78c79f529a209e337c26b3c615161fcb2e99a5343e9e31e7d041e8cc1c2cf994f1841e8258c735a167ce278c20043e52c7b10ba9b0dc419021f11044882a442d220b97052b8575c166e08b70b5b85804160216a97bb8879f43b6617b30461857f526e21f5afbb8f8dc414c60b1305ed87f6c1316178b055d8356d4d6287b153e882e6410b20c590fcb8339416bae431731864dc613167fe0f1b8c598c10ea6ac4e1b8c20043e52afb105b885dc43ee208f1067885e5c19ee0a0f048785c3c3c02ec7105cc821642eaa15b70672876cc2f66afd145388776c17b617db0b458262c17160b6b0bad878ec12d616ab0f3ea69c41afa08d3059282d75ace217617d38831dbace30c777d3882de459d60d7705a988c7bf4e31e7d0fc685e0c13f19a718f3e857f42d860b250669629c63cfa1db305898258c10160a630461857f42eb6168b0b2d91cfdefa21fbcf638c79f528e20b1304618298c2bfa30e1273f651c617b617db0fed8262c1716178b04b58772c2bd60d5b5a68b934419caa6b104ea8771416ba169506bb82a2416a630f3277985ca42ec27fa9063b6bec69d7e1e7d0bcc88814185608c305c5898f411b6edd0e3d8c7db5c76187b18bee96193f7630c0104be856d43b6a0bb5061b82efc3f7e0a7f0ffeb1d44189d93b186a285ebbc76308010f94876cc3be6e73105b885dc43ee208f10bcb85edc19ee09f705078243c2e1e1e0157e8ae2c416261ddb05ed85f6c3fb6168b04c582e2c2f160b6b0bad825ac3b9616ab06ad8e8141106a6b1465885fcc3b8a0d770472b9ac414fa0b99042c821756f2215b6f358c2cf5f561a6b18ed9833541416167cfd58c79f43b668cb10bf9856f43b8ae4d106bb8339416ba0b53415887e342f0609f9063b60ac62ec25e1504be898bc3e0615d304e1999956f218cb18b3e88c1c10b217550429856dc3e4a0d770672b12442eedb8b185318258c3cfa1db36858aa4c42cfa080b159882c4ba1631db305cc8216419aa15b7067282d751fa2d9310ed982f6c3fb6098b0bc5825ac1ab61fbd0bf9bf343ce63a7d105cc85e643f320859062c85d5419aa5419040087ca43b661f11044882a442d220b97052b8575c166e08b70b5b8580416021f97067282d758522e4317318be4c42c360b8b04ad85f6ce6d21fbcfc98c76cd2262d93185898202c3f7aa9318b2d8796c2d16098b0bad85fad59a191318f3e8776c17b6168b04c585b2c16d6175b0bf5857f43eea15e304c687e343eae1ec30bb0b4b43cc631e7d0ed98298c16260bdb0bed87f6c13160b8b0bc58332c3f56096b0b2585aac2c360d5b0b04858143f7a0b570bf9b30c43f1a178304fc8255b986317610bf0acb4419ae0a8905a9b7f43c8631e7d0adebbf4414c60b1305ed85f6c460e098b05c582e4c10a60d8305c187eac2c360cd7367787e3415120b570bb0b7f462e52c49164f07bf471fa2afd1860d9ee5c2c358fd1f3e8bdf469832168b05f587dd4b7d1e7d19598879f34fa34ebf040087ca43e220b97052b8575c3fae0b37045b85adc2c020b010b54876a43cfaadd10b2d8356c2d16178b0bad87f6c5419edd19e8a82c4b5ba31e7d0ed9859f4101617f3050582c4c3bb60bdb0bed87f6c1076168b04c582e2c2f16084b0b6585d6c1996096b0b258772c2c3615eb0fa582755792209e30afe821750da21f970b04833941ab2b791066b82f14107217830bf087e330da3bad105f08255b75a31e7d0fc6830a410521783068485924124a15c4d968c20e41789d2d18fcb8312419ca0d592b84832942dadfcd18ee2ade441aeddcd18af983255f001ecd1ba378200359a31e7d0afe87dd41986098cda68c76cc2fe6167cca68d2ebcd0dde4d1840087ca42ee21f710fe4856db71a3175b056d85a2c10961f8b21577234610021ec105608201361a30c0104be832d4136a15b50eda82ed42e061fd704fb828bc3f7e0a7f0ffeb1d442c8a1e6edba8c7dac1a761f53065279d46f5de0c68d3a8c30f41031c7518672879741ab21fad45a88788c9c6e0abf0b51879bb16a375c50f5f9c614b44a9a510eed82f6c3fb6168b04c585e2c2eb6162b0af5b65443bba7ebf054482e7c3b660a0b1a0682f8c2e3e57090baf87e9440add9518b09831f47fee0b3d0f74bfc843be60d155b28ab94413761ffb05f385ca5c0a216e30af8a31442f220818d728c22a43c0e086767c085ba36ca31e7d04f1857f414c6230705c98214c173e0a89058a9e6fb34a30bb305898cfe418c60bef2c34831f4167a1dd14628b81443ff6080704dd876ec10ce0d170ed383475d0a22b12c628c2ecc3c0e09070583826ec3b760a7b0f938319c112e162d068e858f45625e85184548594c2fda1ddd049e831f42dd20b3d67c0781465b8208a8d028c300412fa08c1058682cc42e925aef190982f0d9201cf918496a7a431f230d77060ab7b836f230a8905a9971cc999de7918432829942eee6d7106bb7ee462ec261150f5d831dc13761ffb59c8835dc3ecad390d9c8c2994822dd391854482d4cb8e648ced1c8f16443d929a916ec8989252601dd919c1b82dc42f6e0cf704fb8283c121e170f05fb835653d220c0d5c40716471522)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5c8ec34fdea43b3ee7a95434cd60416ce08e704dd821ec130e0ac7060b8331c16a64f3b0600898bc17a61f15066282094184a0d211e607dea6182a1dd943d48788dcf53a3892daebfe242d7d87a99c0285a2c3f9615ab05358cfe417b61fdb04c585e2c3f56096b0af5827541ac62804e1d4e74a59b52084f5ed4c5d75bb53491944f0676a63c4689e0f6d4d3d146ebe5e08e6d4cce157a5293295e54b16a42b6e4c657f94b82a38b53bea925d2a66a43f2eff29066b666a6440a89a90f11b1725635189a992eaa42a44489b1a985918dee42eb608db0b4582e2c2e360bab70146faa6182a1dd9515488814974ab0a94e548788c6f7208db066d82e2c2f160bab0b35a3c443e8a0b8f294482e4d25521e17043d8349d65535b5d1cd98593b25530bd30f5978aa66a2a37c4d154c20043e520891054882013795317ab519487eab3953b72958548788c6f72175b046d8336c2d160b8b0bc585eac1756166b478887d15bdc252890af882e4c6f2e17290f9a9ff93615325d5208ba42a66a2af388f054c20043e5217710478a3e43fe535e1521558d60416ce1f6704dd85eec3ff60d07208a6dca610021f2905cc83354440a17710478b7b841aee521521558d60416ce1f6704dd85eec3ff60d0763e464ca63cd6096b5194c5a2c1316175b05ed8e6137a530c2b23af8d0133a5308010f94876cc2dca09e50af28275c11ee15df0f5485e3c2eba862905cc83164b956223904cf85d0c3bb2de291bdc85d6c2d161e4b0bd5879ac180a08056f7082d8c56c1de298f3ea112464c20c3f0f31835b5068215fd0b9485d6c2be2168b0f35b7b830c53213b0b7587bac2bd6168b04c585e2c2eb61fab0fed8dee4d8dec8d11f80bc32413c62b10c114c5b543cca08650532a7f25005294296a148257c2f1e7bbf04cf750a6670a8428ca14db1943f2e16d73b558335b08531eb167888788c164637b90bad8236c2d160b8b0bd585c6c1756c5c97014cdccc2c9ec02986b6bc723005315b706bb85ddc98ca76aacfe4c213c3b3e7bbf05af73f263d6222855de4b1f259e22084f0ecf85d751e91c7c98adb835dc98ca8f48dde4db1943f2e8f49066b7af27e792175b0b4585eadb8c1f3c99bdcb8f2412aa0d63704878f263cfa15e30afeabd243f56098b0f75bb0833b9316eb04f585a2c1716175b1bdca2d236b9330e11bdc757261ac67c650b0282f642ea1c5c98bae83565fdc1f9c985d98781c160e09bb053d8305c112e261155c47c72612baa3891292747266df209eac8e4c76cc16e60d37060785cbc137e15ff05b785915f59235810fb385eec1a0ee6c90f2785d748d65e6c9842c87eb4e83e2f9115e07eb263f5aeac8dd64fa32410fa23b91bdc7ab2765920b99042c8793c2ebafee0d964caf042cb61e5b04ad85a2c13160b8b0545856ac14d6175b3a0f87eac12d616ab1bdc8793c2eba5e15042f82995b192081f30df8f6e43efdd8c9860ab7043319378dd2e777a32610b28b4918dc821f311933cdd04007c32614da64aed864c5d6c11b60adb0b4582e2c10960b4b061587e2cd989df49af97a60046a29ef49ac62877bb5e9317d90f31828131e931f653d727dd2612c654d4dba4d2bd5f6922714cba4c272c2f96168b042585d6d9691fb49854587e2c2d16084b059d82b6d6f11cb49845dade2316930d8b3a577cd2619561eab0b4585e2c2eb6d848d1a4c2d15cc21c3498f66821b42c8a0aa32f97b7a453002351551c8735263e521fcb0695b9d436a930bb3059e87c2c8539e549bac2825f34a93097d063c82d842ef61f7b0bdd821ec2e8e0a670fc285f0c3e39f14986b8825c413a2173106989af5b4293be4919028256ca1de2e64df24c20043e5232050b2d8796c12b6168b04c582e2c15161fcb0695858ac3b96ca490fc48272419420c6943c4879454ea1ca49840087ca43f9216c105f882e0418d208a13d77709263f960b6b29a07f12761a20c4ede24c7f2c1856168b05c582cec11b6b788c624c596c12b6168b05c585d6c2e76b788d224c7b34125af9e0c224c2d8c64c1f84984be82f0d5091d8498f9dade2330931e953078bf48350931dc305b0721263d760bbb04dd85eec3ff60d071baf91c2340930c6d76c470127b9a20bb2c024c36757f11ff8985b1953537f13a98935f085d6c11b6168b05c58596c1856cd88dbc4d71bc54420d330f3e85e4c118615fcc3c4c200417020a8b0b458292c139653a0d5c4cafa41565cb8984b1824b4b9ddf3898454a2a4591820a690f74bf243471316270693826ec10f60d170f0b8984577c1ed8984ce8328d5311cd89eac485e643f32c588dac4f96243e51d5898b3ebe62414f9e5898feb827dc18d1c5898f948255dd311f98984ab828f43e7a1f2974c4c31dc18d1a989c84485e9415aa16d55b4487c44172e0a570aeb87f5c166e08b70b5b8217412ae1e65053287e5c19ae0d595bc86da27e5120b710bcb85edc19ee0a0f048785c3d351259610adb66a2618ee0865053285ddd89220d76f944eb225251209e3255764a263b660c73275f68a26180208a904f8876dc3cba1f7706acbfc83d913c41105376b22789121ddb0fed85a2c2f160a8b06ad976bc5782c888e244c79f416261e834c446e22610ca0a65424866227511288892ed76a22616dec889863793afb11130a8b0b458306c2cb69f60c844c7ca43b661fd347848237419ba0d37060787ef59e12164505b773c26a9d20b6ec784c7ca43b66ee09057285b943dca15e504eb8775c11ee1ddf0b1f85cfd3a120a450637879f5a21283095648879f419860ac3508485e3306131e7d0af088fe42fb229c0ce84c27bd6212a5090bc7831bda212950932e2886832a130c3f0fb6963134a13085904ea85bac13d6168b05c582a2c3b96161b2e99830a5d9a20828d884c591418ddd109856dae344109654aed084c306c1236168b042582a2c135663e90f7c7b82789e208450622829142c8a1ed571f88220c14de0957063b879bc3ede0cef06ab85dbc14ee08cf5a4885ebda412bbf10b477482619ca0d590f2eb40242ec2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dcb0414830a5d2720a5d2a7a7a4e611ca17650ecf82d7c17e21f891a00744e62cfa1ddd04ae8957c11cabe39041e85afb7c7308a906b6823d4db2a094d0b6692b0c185a0c1906c4758e619ca175d112f798e70db21db2d31cea8e4111aa9890f119afbc2d46168f0f2ea2043547390390422831142c8a1e4505aa8235415aab4910bd7825bc3fa68fd9119f98bd43d760bbb063d826ec2f760a7b067d8341c19ce22851ac082574db5e08e50bb287ebc10dea14906b7877441ada1e710b989f75b20731fd3701cf1f651fb2096f2abf8293c19ca4ebf0f1192e95db51afd9f1f48d7548b7d8fd9f8cc85e943c6a09350472833942ecaf658e3ecc5d8543b2096f55eca300410ba61370b476af663cfa097d05d98788d23b21ee30fa18914c1106233f0f5d856ec17760c7b04dd876ec2f760a7b060b8365c2e2e0ce7130887c0cdb5e17a50eea85d9410de1f9d0ae9832cc2ca615f30f8582cf414fa50ef2434647662d1e5c6526c268766be5e37b92abf8788c2eb608db307285a2c171616eb0b2d830ac2cfa4ba538ef953d42f4a42eee36cc22357f1186d99a2f953bca756161aed6cc20043cfa0d8105ac85d643eb20cd90b2b82edc3f6e1fcf051787cbc155e09af4e6c859143e9d9cd9eeac832743e9ec8d90bb097cbcf0de1e2338ef984dc191e1e652c7793dbc1956168b61248773c2eca54f4e46cc7f4daeb20c8f06ce879943c5ebf6978cc8788c11ca17652c778273c3b9ec2490b45832ac3cd64f6f0ee48b3abaeb30ce553acb54643c5da7598ed985a8c1ab2b79104e78299415f20cab055585aac2d16098b05c587f2c12d6095b0bed82c4ce9b60a1505f985713bab31f4f0b2287eb592b20c8f42ac85e9410ca0a650ee78273c1ab21e5d36b861567c2d20aa3067285a8c3c5e175d309bbc66392b31ec96808879943c5ee1690f11a05642ec25b6f27b7605671a321e350bb28773c14ba58ef612485a2c2cb656fcfb2ce49643c9e168f06c78b15c171e178f0adb8213c3f2e16450fd6ba9663d62b7111bdc85d6d6b32168b56f487a3b24b31f290ed9a316588b208dd066e834dc181e09bf0aff82dbc2c8abac8c62cc275c11ee15df059f831bc2c8a9dc9109d7116671fe08010f94b7e642d020891054885a4412ae0cd70b22829743f5a805905ab9bafd29e21e36c02cc30543bb2bca9040277e67f73216450f2282d5411aab4910b37831dc3f5e086f052e87eb4dd7ea14906b77ee661002ad9904c0831dc1aeee4d10bbb82974139615cb0b458262c2b56175b0fd5a3c446f721677375f87fdc10dade90d6cce36642cde9998c6cce16643f5a557edaccc5d6c11b6168b05c585eac17568f10c2ccc29743f5a48ef522485afb3333095d0fd69e3fc3c46ed19296f7c66723928d190b3787d3c12ae0c770637823bc14babe99cf4c821657a319e998fd6a4c64108a0c455a4885ebcdd7e0c01045482ecca0ae98991ac082d9c2ece1f670673826ec3b7617bb053d833ec2e0e17c70f438341c2e2e0c7b1308ad26411820d31190985ba414aa08c9045a961bcd7e1b499845482ecc2da20c710b9892c642dd215f3044a85a24e58998998600825f442fef01151c49b6bdce3217810486834c49c6e0c710b7a827443e0677c55a8c831e414aa08c952a496bbc2bda09bb060b93cebce330c0104be823043dea16d105a6831c43c1a17310f81ad464f06e168904dd859ed94019319c18caf46518021e23601460c661adedd195e8cf76a42d1ddd19c6008788dda33afe14c646b466182ebd410f0b634662c8a38ff6a8c6d46773c208a8ea8cc7eb536d2ace9670c821657232bda90bc76e466b74ae9196ed487e5bd233e1190f7b877bc109e9da91102986fc56e616bef08cff8650432220533afbd243fc33ee1928ef859dcc37e1ff6f70cc7a3cdd7e164ee70cc20043e52e1e94af4ad064130217710fb8823c417521e010b8082aa42cee0a5d450c9bafc3fed8a198f66bf065bd22a391610c856dc3bc26648e10cfa06411518219eed4856dbf8331e2376d4a8e242b6e7b5d7a0c9a5839833165b5ae494cfbe8331e134f486d06788320b57052e9bafdee921e36e20cf20643bde0a5d4c0c9bafc2d7d98198f66bdd23d033eda96fb48d60390331f2949f487b24aafe741f3ecfa3004193a168b05c58788c114637b906258792c119616eb05f58596c18560b1b04cd963bc15b60c69042587e2d39d2cb89066687cf464460cad05faa8e24db5e204330af64fa739d2c3e8f1f4f7d25619237b8e1f4ed7a43d1ecf1105a28dee42eb6168b56f4c596c974a7b571ce58593b6bd3175d4ed4b3c432bd309d7047b8577c13de213b0b75857ac2d16178b0bad9d07c3fb637b90bc785974c37e21a1061f787a63cca08650532a7f2528528029577485e3d91d2099ed774eeba43c46358105b387d9c19ce09bb0bdd829ec3ff60d07063db3f2375d3e2e90f58b17243d1e4ba545488dee4168a7b570bad933bc2c9de2e9864ea278547129ce945488dee44772b2a8ce74ce70ca84a5f2ed674c20043cfa0d810bac87d6418ae0bb70be7824043e020ccf4bb4a23a43cca0a6506478273d91d3175d7f94623a71ad21ec95fb48788c168a095d35aeabf84a5be1e1328b86fda78ad21f28efb4c2d9c3ece09bb0bdd87fec1a0e375f0b949eacc16519769842c831642daa22050fe585a2c14960cab12c566da610021e7d0ffca85a41b0217590fac8315c176e17cf66b487e6418b20cd5110287f2c2d161e4b0bd5955939ad3f56946b4ef6a4191df5698f9487b243cca0a5d58b48788d8ad30af9065585aac2d160b8b2ebf87f2c12b617db06349bd6c1625b169d1c496d75ff120d2ef0b4d2eac15f1a169c114b0ea43d92085947348275c11ee15df109d881e4e83d8e69852e8200574d209814994b82a550d2a3892daebfe243fedba69840087ca5e4d21681044882a457952dc60f934c7ca5b0d233855e94af2a4e83e7d9f460085a2c17161e231bdc8792c2dd60bab056d963bc10960c690fc5b8aa4122a09d5579082e543bf2) (ReplayFast.packedGroup 6 0x166f0fa7833bc18ee095705b785ebc175e0d570477829dc2ede0c6f531c832741b3a168f06728356510220a11308a938ec3d7615bb05dd826ec3b7617bb0be38305c192e0b47068385c5c4c22b7450ae985acc2ca615f30b2a92c65ca91b7458454825f5e88a1f03125b8254c10860c950485822d4127a38e0f5a2c25f4176616137a228270c10261773125b64d17e88a9808f1a2c23bc3cde166f0fa78233c19de0a6f063b8255c16de096f0bd782ebc1aae0a770bb7831bc2e221611068888cfc3d7615bb05dd831ec13761dbb0bdd829ec2bf6098705238589c3e4e15a705f38305c2f0e0b47040b8365c1a0e08470b9385c5c19cee6450fd6ba6e3cc8b0bb37a22832746b0221ad130887754106a08e50bb2a9414125aac4515c9a89142ba61fe31d096891612fa0bb30b09bd1143e06081304a985dccc841ac45fa2285cc43f627dd6fa22c25f417661e03048187bcc116e090f0557824fc2f7e1eff0fff87eb450f2e1055822a4113e08bd01140246c116540ab2a10fb7641179bc2d8790fb768116149e167f0bf7833943eda4b850532821942f3ec4910faf63e161b3a99b8fbc2c26bd39b1b785f3c8821946ebe177728d993d138f0b0b8b3ecf61e1611521faf0fd2821bc17a61f4928d99f19d170b16e90f8492d3b670b088d51c297cbd7b0a8d18d1c2fc6649b0a168f4600af6163c4654f4eec2d53d5e3319d858f94a92143c320ca9454285afde90a5057119f858441a221ebb063d9335c13760a7b0b838339c6b0254f5041a823942eca1d9f05af826543f1209d50b7587bac13d6168b04c582e2c2b56094b0fd587c6c3b9616ab05e4857c5b50a1def05a882744fd5e15cced42c2d8c3bb23d97067c82a143bf18a85ca429415c467e16110688953d44e321ebb05dd9335c3c6adc8584dd85eec19f616270f9385c9cacadf4858f9e828c4a0d24a74ca42d368c6b01e4858b66830b3490bf8850ecf82394d16df885856288cfc2c220d110f5d856ec17760c7b04dd876ec2f760a7b0afd8261c148e16270f938569c17ce0c170bc382d1c1b2e0d07042385c9c2e2e0ce713088d604a9eaabe10eea820d42eca0b5f528285afdda0a09d50f4a82c7c107abd050f748d0042d16171b04b18b2eb7a0b4cd70b9887b8c5725ed058b7587bac3bd6168b04c58212c68021f1b05ad9a7d34a0b08f506b6af8e4129a1e3d06c492b0b320b1f030ff1857cb520b8d190f1a923bc2d7e6e890f11abf84d6f9e1058400879f4173217990fcc8216418b20cd50b6ab9014156a16b50f5a820dc3dee15f705ef856fc2f7e087f068082204109e34010b458792c1836171b0eed833942cdeec054a0285afc68be098d1d808fc042f7a88c90ae67b01619ca94051a2f8263416260a9d6a02c358dde919405dbfc832fbc80b9af97c02ae01419eec804fc02c283d9009b805d402826dc2e1e088f28ef6a017800ac805910287f2c1856168b05c58776c11b637b9237c7001610021f2905b885dc411e217970487856dc19cad7f90446adfe62e228d18ebfcc2fdcf0aaa1b9064eade441aeeb5f90bb08284412226115208b87aec2b760bbb063d859dc13761dbb0bdd829ec168a4e3b0ffd85c1c182e0c97063385c5d303298090ffb6d7e68e121ffb04038301c13761dbb0bdd8781c1a2e0a970b7d8209c4c22fef968fc8262c17b62972e8fcc2ecc12d61dc505c98c3cc3be62b12ff7cc79f43feee6f90eed82f6c2d16098b0bad825ac13c615fd041c82713cdf333f905f1859dc12ee0b45602492c6445059af9863b829bc14ee0d5728ef62be61802097d065a826d42b6a0c3704fb877dc2fbe0bbf0fdf829fdc9f222050fe5830ac2d160b8b0eed8236c879a1e6ef27ce2de4193a1e6f6c7cb61e591f21ebeec7cc3674f0de0c4f0bb0ac34391f30abf06b6b43e596f20c4ee87cc7b2518027d9f0f329d07c3c4637b90451963bc1716168b04a687d6c15b6627d0615827ac1396098b0425823942ecab5890bb587e2c173e175f138a901d396f317117e2462de63fa6ed790f37955fd43720c4f0b8882afb86f3097d05d985a4c3d26099378dc675e6125a98c8f6bcd3afc3c46ca792abfa86e46f72175b046d983942d160b8b059e85eac2cb60bab0b3e92e94640a1ddd25f7a45e59cf2441f0b1b645e6180208a90ba087da4111e1db73d1d83394eecaa2890532a3c439cf30c0104beb59e4136afbb0eb3ce99e42e9e094f485c699e612fa0bb30672aa9e42d261e9304c982bcd2371aa79b0f7a42e394f3c6d906ab833bc3cde1f6f053b85dbdc071a279845482ba417ae16f70bef834fc117e1e690537955fc3f1e0ce5583ca86e4107e175d7c3c8788de0f2cd40fc3cc5d7530f2d879e60c8e72b30f30a3f06ac96d758ac21735703c7c1e75fb25e5ad83cc5d84a35e1711041f781e612fa16270693826ec10f60b670f0bbcf833f730c0104be82b643db21e57043b830bc195e16af0ed7a36e4119e557f05478356419caa9110f1185a8c125e175d49dc821948fe20bcec9dcc5d75ec2237b90bad8236cc1ca168b05c585bac2cb60c2b2177859f31b7317610467955fca35e0a8f0b88824bb4b7316450467be6e30b736bef4cdc7e6e614de1e6f06abba6e33373088d54c47a6e619de1f6f053b85dbd4c71f1b98672ba2e419de91b9f95ca06e54373088d0b51aa6230373177f275f85d743c4637b9047c87acc9de6175b060b8245c2d1609bb053d8596c3d761e070b038c8151e9243330b7f978fc3cbeb59904ef7cae61802786f2f979b1bc2efe1e230bad983942eba427d0b4582cf49de60c170f0b8245c2cb609bb043d829ec640a0d270b0385bfc2e52eb4106b682c843e99e8b98bb0833bcf0de5f2f0bbf8788c2eba4394c85cc20054c720d010440859bc2c8ae639065f87f4d1fb217616b1c8213c3ccaf3393a958596c12b6168b05c58772c10520c29749c88cfc18f60a7b06738d604db5df3398f1188cfc1a221ebb05dd831ec137617bb053d857ec2c4e1f270ad38305c2e4e1717067389845a272165b04ad85a2c1716))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6cf7cafd1153d32096ee7cac22a415d20bd70b7b85f7c117e1f8f0672b8994193afb95cdcab2e55b0f20a6ecdcaef654107e8b9565cac591414dd8b95d2b0a4e542ec251af053764e561ab2ec897a22857bc168a99a0fecac7fe53dc1bd958446829bc2c8aa2790b88bd6539b2b0a654788b5653eb2b9ce9140ba9c83ab2b1f456f70656563e5208a905d9bd1143d92bce50b2287995412a0be50ff282f5c2dee0c2f05ef85f7c117e0cf3513cb4044fb3e8c01064e820fc17161e2306a5830ac1756086b058d8266cb1de0c690f58b2e24199a0a3f06b6823d5592a233f2dae9555d5a32162704dd82d9d57c2bc950af78f7443e6a0935703c6f256122ad5c906b19a87c3bf1ac958b09bd1143d7615bb063d826ec3b760a7b0b138305c168e081706739b654129aabe105fa878343e7a0cad4cf08204c3fa21785068f682563e52f44561e2b0794aafe7d9f46008dee4193a0b8b0f1182b6c1a960c2b05d5821ac13d60b1b04cd8256cb1de084b063487e2c3c3227150f58b2e24199a1df3628a832bc3b5e092f0597835b411ead515313e8253417ea1f3d0656831f4163257eeea8ac23942eca15cf39cf82f3b8a2b08a905d9a2be5b02af415648a85b743e6e61eee48afd115a42a16370bfb859fd942af011770a82d141a8a17ef0f8f824541ac66a1ef70ac7ca43b66f4450f9e831f417c657ef0505877e4132a0b196ae487d7c2fde1dd11d018a74c12a6f9c8e50ac23942eca179f39cf87d7ba42bf445410a824dc1adaec153a8f60857e88aac150407835b4db3eec158f1abc723582bf4456ec2878d4a5bdf41584be82ecc2d261e930579826dc2efe16ff330fb2044b6b9d815f40a826dc80a9e8158600822a5e88aefe50578827c43ed217f70407835b411ea7757047285d9416ee739f0fbb7bf971fca163704bf993d31fcb08a905d98584de88a16110688a0f942dba09dd0aee87cdc11fe233f047a835b43d7609bb0f938569c17ce0c2d04168bc4c3ba216e2c1f2c30041152e9e50f48826441b220b91049b823d41ada1f3d063e82f8c3dc61ddd2bf78235c185a169506a296d3c3e4de9e5fa22b7614467e4cd70f1a824d4d0be1ebb05dd89c65b909c1e58400879f5e88a0cb5055a85ad43d6a08370afb858bc2b7e087f068082204197edbc5064eaa4142ec29d85119f87aec17760c7b04dd85eec14f60c170b8b8339c4c2235813312823942c2a1d9ede72f29942cdef4450537b4994193a08cf06778355c14ee176f0f37825bdb4ca17a50f1a824d41a6a1dd50472947bc3f5e96650f58923bc1ade092d4652a8994188a0a4505aa8235569221ee9061e82fc42f5ee1650400ac2942b92d3650b2d8796c12b6168b04c582e2c1516162b53a88794417020aa104f18778d6ea1d365863ebd294167a17910454825f41766f4450ef9ba5942dd21e0704838341c160e09bb0edd85eec14f6722106cb87d9c112e173304a9a64156a91e9658600bd1142e620c7111ce833ec2f0209bb18a1785961152f4451ac082d9c3ece09bb0bdd833ec1a0e16e90b98831c42f22f4a55788820632ccbe1a546008788d2b4a9d7906b77e996181a096d3eb776997e88abe990bb0b86956709ca65e1e283675f38a0bdf7132749973c4aa5b94fdc789974b72a278d132c20043e52f44505378233c19de0d57053b85dbc3cde166f61e2acf1412de0c9d6ed2a7a657d4a17a50f1a824d41a6a1dd5047285d94a3de1eb10bc8923bc3f5e0d6f465283114148a0b55046aad2442f5ec7a50ae4a232415821e4b0b4582a2c3f96cd4905c0858c418d1c7a5fa22a5295614a35810f9982d9c2ece09bb0edd833ec2ff60c6778a4831c4149a1731069885b24113a0b3d134677697e88a176170d2a3005670a1e23069a82395234a95a5fa2283444467e1ebb05dd831ec137617bb053d857ec2c4e1f270ad38305c2e4e0ce7528264697434a0d6ef0d2c21150349a1a58f1aa3295034b0c450522b8d137d4bf4454f4c85e943c6a08e528f787ebc91de0d6f46528311411aa86a504dead2930d4b08010f94820f418fa165b0f2d8256c2d16098b05c582a2c3f960d2b0f8d8772c18d299110fc4858c417021ff105e48270412c617ccc652e63251801f4a5863ead2962e7a09634992652963e52165b0f2d8256c2d16098b05c587f2c12961dcb063482d443f121ff105e46c29610021db30bd9877cc12c6083d499285e452e4a09e36b9285a2c3c96171b0b2d82d441782204ceb92fd4943e5197258400879f43dd21e516c9285a2c1516175b05c082124759a15cb04c582aec2c16085314e064c97da4a0bf153a8858ac1256098b0bc58796c19363a36f692c7ca413c6f9250b45bd4963f960d2b045582dac3c760c690fa987cf46ca5f9258b8d8596c746dd925845482ecde88a09cb065d8eb342c160b8905c99c88413761e070b438345c2dd2586f0af97789618aedad8cf12c20043e52a0250b4087c4411220a9105cb87f5c166e16b70fcb828ddb44a164504ab7689612ae1e657a2287f4d1fb2176114b2859f43bbaf4450b0883444467e1ebb05dd831ec137617bb053d833ec130e0a470f938341c108e1727067388a146b02e0250f1a8239419ae805905aba2094107a1e36c412fd1141ada4daf0ee8823d5c909e025fa228acb3404bf3c50b22a2be5b78a97c50adb87995c9a209cb0ee5a3f162d160b8b0bad85f6c879997c5fa22955fc3fa608570ba7876dc129ee038ede2fd114106e1ef70afb856fc10fe90b8f9e2c59bd678b93c5063ba96e3278b8af906aba8f1618eee9b8e1e2c22351b8983c5842c87b543f2e0c4f064785e3c3c9e0a8f708263717b58ad6c54ce285a3c2cde1f4f063b8255c18de85b8fce2c2d64105e162f636c667162c8a91c505ac8295c2f6e082f0b17955fc151d91c5f31cb871610021e7d7a22a86e42eb21f59066c8315c2cae0bb70fdb85f3c145eb6c58f97bde13ad8b0d9d0fcb856dc191e084f0b47859142d46ad10ed62c5cbc137e465547c28793b958be3450446831b414de08cf05d9bd1143cde) (ReplayFast.packedGroup 6 0x178705a38319c102e0d07042385c5c19ce1faf1308affd51f6a086f21c9824b5268a723f75a282fe4680a63ff4c248dc7c2f5e93b10b4a82e13021b1e7d7a22859155fea17990fcc833542daa78554306827f42fae15df04dfa501418dae104c306c20043cfa4099690685d643eb20c5705db85f3c15f241d911027483610021f297a22b003411220a910b48828dc18da9089064ea20456f220cd7402c82d5c168a8c35048882844c22a4e3b0f5d856ec17760c7b04dd876ec2f760a7b0ffd85c1c182e0c97063385c5d0de9c00d8fd6876cc18e6e404dffac22a5e88adbe10fa4a2e135febc7f5069b85cbc137e1e7f793a831b41aaa1f555c4471fd7e88aca755afa8219414cab3f54a028767c16be0c6d7788a471367eb9df564bab28d4c22a83f505fba2bd307eb0c6d0b51a86e4193aa774cefafd114146e16d7066b831b5de22a1b8dafac20043e52f4455d7a85a0411221691043485aa43b520a37651a9e15418daa1b90bb082444c22a0c9d0f5d856ec17760c7b5bc8826ec3b7617bb053d8335c3ff61707060b8325c18ce17170673ace4416ae86f5c9a2b0a443c6dbaf5d17a87f7c197e0bf7651a9845515eb1fad7a22b80e526020c9d0f11886b345eb08010f3ebd11418da16a348e283274153a9775055a85ad43dee15df5bc88767d3eeac8a1238487fec13761f470ae38231591ea6e890b5f723d63d9aef490eecbf65417aa0d453c7982c7c16be1e95055c8dc7da3920af8cfbac5d847602161b05c585f6cdd120b136a0285afb2eeba775047b9a2bb4eebf445651a85d841222611528d787aec2b760bbb063dbee4413761dbb0bdd829edbdaa16770ffd85c1c182e0c97063385c5c19ce9344d6bac31b412ae0b6f653a831bc2cdef445063ba8f152e6a0c9d308aa20443d7615bb05ddbf9d43f75c975fa2283565d8ea0c6f0fef8299418dae1c504cf832756f21fe7584dd876ec2f76087b5bc8a1e143ff60c170ee385c5c198e0d493aef799d6168a0d4505abbaf243eadfa75849a825642cb2ff350688be44354eb0c6d61e2729d63c5e0c6d4faa7c9d63e521db3046e83374181e172f04df877fdd8ea1e7f0636b3c2418f9ec758b88bfcd358eb0c0104be832d4136a15b50feb827dc145e1ddf0edf831fc14fec875042c87b54189ecb794f6a721d7e88adcb50fd6b93e360eb0aa3703a741d62e220ce5446a781d610020b9d4ba4bcd24185208290f7c827e42f8215a17da482e031f6b097d05e1835e36f6b0c0104be82d6415b21ed9052b8795c2f6e08770417858bc195e1daf0467b4ad5e56a088d5cda82a8c12cacdb54c0882a3c1ab2165d61a482cbc3f5a9bc16ae0736d63e5217617c0882a3c173abc494ba4a31241052b7496c88831a3736ba9110f118dee42eb608db066d85a2c1716178b0bd5879ac2cb60bab0b3587eb53f729595064e82a3de88af81106aca1ad5f96a39cb0597823d470ae39d54eaa8573b0d6b0acf05a2a6ad4a58a0b2ecd5ac22a43ba23dd15ec0829a46fc1f2b5849785a8d5221d2b58bd287eb53f720ce5054782e754129fcb586b6bfe24165ddcb5842283114148a16450467829dc18de94b50fd6b7893296b166f06ab8255d958af4450fe9a42d419ca176f1e2b831dc175e1e6f5e72821b418da597ec85ac33bc3cde176f7f9a831ddbe69ff35fa2282235e331df3584b7831b57f129595064ea895564a9f735cf6aa68d412de97358636bc1157f12d6c5064e8355c2ede1f297a2287ac41ab2a935449a833bd102247095bc88788c3ff61faf12ea8d01464ca63ff04dd830543c0e16870fa38571c13aa08c50b4a9e3cc10deb9110f4a831a5276217af3f99bb1841adda93586aab04d5126b0cef7a2282ebd10220b450f118e0dd3341c135fa22833bd102247095bc8a1e143c461ffb05038581c3f5e63ff04dd821ec14f6371f068b8779c122e086f1308b6f83346b083f536a831b5e089ca358b228217410021f297a22a4f543e22089105488575c3fae0b370b5b828dc18da8dc576d4a30d7909208a90b0987af5e88a0d595bc891c2591420cd70ffd8201c180e805904dd876ec2f760b570f038219c1a2e09970f3d87c1c152e16fb04138269c168afa211308a1f5416daa0510b6883224aad20aad0f98a74042dd187d5845482ecde88aa34911419196d80924b190b7485dcc157a1e99145764f5610021f297a22a7b555daa1771047885e5c19ee0a0f0b8782aa42b520bf73c2a831b51b8ab78506acade448e120d770ffd8201c180e09bb0edd85eec3c0e0d17054b85bec104e26116f6ab9be417b6098b0b0ab47e3bdabcf910ffb67b56157e0c6d457c6bb57edaa1fd3476ac7eb52b29f6d5d36abeb5412fe0c6d0b51a62834dab083f0636a81259f29fad58f58a0b5515aa0c6d28d7a47143d1ac410c56afd1142c6e177f0527835643f5af3890f119cd1305abf445666a87b3531aa16370bbfad354149dccd58fd6a6355b0f2167eda6ae20443f5a1e2350227935616e20b970fdb857dc14ee17f70b22a635618da51af48e287a355a2188d58446bfd55c1aa1fad66aaa0353c1abf4450fae8583d239180d5cfaaabd53feabf4450afb856fde3319f55862b85f3db5b1af558454bd1150eaa0b710fb482e5c15ee959510198aa2ddca987558454bd115e3320b370507858fc12d2176f4aca85914129e1eb164608788c6f720d590bad85a2c2cb6c56156aa67556182a15f166ca6b55641be08fee6aac22a41766f445042285cd5dcaaf1990fae85b7413ba15dd059b8283c3e5e163f0adf825a416d21f734aca8253c3d62c8c10f1182d14183ede557fc4823fbbcabf4450f6694773dcab08a904be82ecde88a0b710fb482e5c3f6e0af70b07a565440661ffb0b03826ec14f60b67068b8245c6b0245e520a56c957e88a0d570bb7a20442d1da2558677829dc1aae0c010b0987af5e88ab4910bd785dbc2d1e0d5977ca822348e12c8490ffd8201c180e09bb0edd85eec16f61e07068b87c1c2df6082704d3a50044c22b499046085d241a62f849190988a0d9202)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa6f72e6833943f1e1fad59e67a0b7cb9a0ae50aeb833dc3f9e0c2f05ef878fc3e7e9dcd4d1a87ac5cb9a1fad0537b9735679a1f8f0b8885d741152e5cd057482b942bae0bd7067b85bdc3f9e0c2f05ef85f7c3c7e1f3f045fa3c841546fb94d9e6f973415ca15d7067b87f3c17be1e3f0f9fa300415469594cee6f973415ca15d70fe7830bc2fbe1e3f0f9f87eb5c209e5cd8600825f5cd9a0b59056c87b6414ae1e570bdb821dc105e162f0457832bc2b5ea08d5bda82164440a1fcb061585a2c17161ddb046da5b3418da092f3c328233c6f72ee10cb66d0f34119de6cd8600822a5c19a1e4106a087c4419d217970b2b8775c106e17370f5b826dd411a1eb15a6685d85599a1711042b8355c10b21e65583aa3b53599b16370636b8414a35e0d56da66c7f4c3f5ae1054aca8215c19cab0cd68668788c1aae37b90bad85a2c2cb670cd7a22b00a3619bca357b9a74336111a175d4d4878337019a1df705dfab1d3019b38ff59c6a7d342c8a9f0ccfa6c7eb5078aaa7547c6a1d341a6e0c0f04df8af043c9e095b63c282dbb0e9b08010f94bd115cc9a0c810b40822441522086905cb82cdc2d6e1f97051ba7894193a0b9d04ab87995cceae54d7f9a923bc11ca1e37066ba016416aece916b2679537e88a233f0688858443d7615bb05dd831ec13761dbb0bdd829ec2bf616270f938569c182e17fb063385c9c2e2e0ce713088d604cc4a08e50bb2a94143c6e964d6b26c258ca8c1964dfa22be993cc9b1fd375c6ae9343dee15df4dc66e937649a08f70bc7831bce83e1e650b4585bac4275b24dcf1283275989af44d0bb0a7135fd2209cb0ee5a3f1418ed9c4dcaca85a3c602e6c6ee626c5c3d2b2a174efa26c20043e52f445682685dc43ee208f10507878042e020aa90adb82fddfe6a1e35247787fdde88a5360e826fd1152b2a0a4f04a785a3dfe6afa750bd2878d411ca176506c7ba964171d8f8d8400879f5e88a0d810bac87d6419b20c5705db87edc2f9e172f5b6266e372b2a084ef5c6c2dc4172e0af70b07a56543b6db38d8600822a43d92818d057885bc43ed20b970fdb82bdc2c1e088f5046bd1141ab2e18d0bd6821b418da080f0bfb85c4419ca175d0b1487fec140e160704dd821ec14f60b67068b8349c122ef8c0f0c6f84143fa6b08d726a6063617661fd30672a523415e616b70b87826bc2e7e087f0effa82343d620d590fd6b841586f20c9d0677baa35211a177ef546c22342e22cf110f118dee484fa175b060b8245c2d1609bb053d8596c3d761e070b039eb9486661e5f04ef945a56b327a3f37fe652363d620d59604687d74166e0a0f0f97858fc2b7ea08d0bb787eb5c20ad08d5846c5d75a0e9d08d84bfa4237946a17613c37682363daadcb4e046fb1d5021a096f0636abc353e1b1ed505b7b72d35e1b1f4f7a22859bc18ee0957063782dbdc20a9735636cab5d42ec20911050898454193a1ebb0add82eec18f671df4408826ec3b7617bb053dade443ff6170704f38305c192e) (ReplayFast.packedGroup 0 0x39735972ae5cd7416b10b410b20ce50fc7710b7cb9a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 111, 113, 125, 128, 145, 168, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h106, h111, h113, h125, h128, h145, h168, h193, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b62 b64 b72 b84 b96 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7ff03ff40ffa1bfc0bfd01fec3bf81bfa05fd0cfe04fee01fc1efd077e81bf06bf415fb017e0e7e833f409f831fbc11f801fa1f7d07be03be86df60b7c037d0ebe835f015f70cbe04be805f43cf81cfb033e0d3e829f404f838fbe0c7c047d043e801f07ef41f7b03de0dde82ef407783b7b836f01274113a009c1f1d078ec0e38363a0b1d018e0e8ef068e028e864741238023a1e1d838701874343a0a1c021dc0b78383a0c1d020e040ec00383fda0fed03f60df6fc17d807da1ded06f602f6867b609ec01ed0f7683bb01bb70d76057680bb439d819da04ed863b023b401da1f6c0f6de076c1b6d05b680db075b41adb02b60cb6825b402d83cdb839b019b434da0a6c026d871b031b408da086c006df0cde07d681eb43758175a03ad876b036b40b5a19ac09adc03583d5a0ead03560d5682ab602ac1cad0256822b002b787cb03cb40e5a1b2c0b2d0196c3a581a5a052d0c960496e012c1e2d0716818b068b60a2c022d0e16830b010b7f0416001687f341f980f9a1bcd82f300f343b9a0dcc05cdc3398139a01cd0f66076681b361acc0acd0166873303337813306334119a00cc1f4d07a6c0e98369a0b4d01a60ea6e0d4c054d0ca68253005361e4c0e4d0326869302937c0498389a0c4d02260426801361f8c0f8d03c686e302e3701c60ec6836340b18331a098d806307a341d1a068c1a8de0a8c028d0e46832301234111b00460f8683c340e18361b82c300c343a1a0d0c050d864302434021a1e0c0e0df818306834141a020c1c0d0606c0818101a000d0ffa07fae07f41bf505fa80fd077d40beb0cfa04fa807d43de81debc0de835ea0af5017a0e7a833d604f418f5047a803d07dd707ba03ba86dd416e806eb0eba06ba815d432e812ebe01741e75073a819d069d414eb013a0e3a831d4137808eb821d07ed41f6a07b41bb582ed036d40b6a19b409b5e01b41eb5075a86ad02ad4056b0e5a025a802d43e68037b83cd01cd4366a0b340335874d034d4326a09340135fe1e340e35031a868d028d4046b0e1a061a810d43d78106b83af000d43faa0fd41bd5035ec17a807aa1dd506ea02eaf0cea04ea807543da8357a0ed581b502b5439aa0cd404d5c157831aa08d5006a0faac1ea80eaa1b5505aa01aaf87550155432aa01541e55072ac0ca8057a1a55052a0e5ee02541c55062a81150215400ab0fca07ca81e543728172bc07283b2a0d9502ca065e812f618bc08bd005e87a503a57034a0f9e86a541528052b0e4a024a8225401283e2bf078a038a86c541e780e7a1b3d82cf02c54062a1d140d15c0a28322a0915008a0f0a8385606141a15050a808500cf7874f034f40a7a0c140415040ac00283fca193d07f20df2e0be405e50cf2824f007961ee40ee5037286b902b97c05c839ca013d067202728639608e400e50fb283d901d970db20f1e838f416c80c7a03658759035940aca19640965e01641a3d0f32869902994147b01320e328319408c810cb801907e941f4a023c07a586e902e94387a03a41da5fc0b48334a09a5061e021e806961ea40ea5035286a902a9701520e52832940948014a1f2583c901c94364a083c0325e1d240525001e87f706494124b00920f12838940c48344b828900894384a0c2404258209000943f8a0fdc07ddf0dee05ee81f1437883d8a0ec581b106b14158a0cc404c5c07b8318a08c500620fa283d1607440d4502a28651025178051079141c8a06441a450122c1888088a1ddd04220022e1f840f850dc282e100e161d840d8502c2866102617e0e84068506ee86a102a14050b0e4206428121411080bbb86770277403ba1b040b050182c3a081a0a05050c820482f00820f02838141408040a1c05830101014100a00041ff9c3db81ff207f90dfc076ec17f007f21df906fc02fcf867e01b7403f206f81af9017cc39f019f204f90c7c047ce00f81f7907bc81de06de60b7803790ebc835e015e7865e025e402f21e780e79033cc34f014f202790e3c063ce04780879003c83ee01ee61bb80bb901dc836e066e7fc137003721eb9075c035c86ae60ab81cb9065c86b7012e70c5c045c802e43e701e72073986ce02ce406721d380d39e05381939009c878e038e40c730d1c051c808e438701873810e020e400721fd80fd981f606f6417b203d81dd9f06ec02ec867641db00db20ad980b60736419b204d818d9c11b015ba00d90fac07ac80b761b58035906ac8156065678256005643cb20e5806590d2cc14b004b21c59062c022ce085800590fcc83e601e661b980b9901cc876603667e0598199904cc806607a641d33034c0d4c82a64053039bb8326033740932089800990f8cc1e3009ba0719058c0e8cf068c0c6e8146411b801ba01198786038640c321a180a19c043038320c19020c040cc00303fd207e90df405f4f80fa077a41bd205e81f5d0cf4c03d03dd20ee903740d74e0ae802e90e74813a063a411d300740fb483d740eb836bbc16b806ba0f6903b40db4875760b6803690eb4835a015a70cb404b4839a40cd01abb05340134871a418d008d3f821a001a43f52055c07a90dd4c175007521da906d402d4e19a809a900d487aa03aa40d530d540154872a419500953c115001521f2907940394865760b2803290e94834a025770c940494804a43c501c5303140d14828a404503853e0c2804290414800a07f241f9303e40de482f2407903b93837201724339209c801c90f64c1d900d921ac905640164f0e640664813243190119200c987d203d240e921b480b49c06903a920d4900ae02a4c3290129201490f240724fc0c9034920a4901240e248797608481f8907c481e206e2705c401c4876241b100b1219898262006243d120e880689e1a880a890144839707224191302440444802243e101e1381c206c24161203081d09834206424121201081e09f070403048682404100cba1c09830201024101200081ff1c34b81fe20a5d012e03f8c37e017e21c5d062e0ef8f06f802f8867c413e003e21ef183bc01bc435e20af002f1c39e019e204f10c78022ec11e03ee2085d07b803b8ff0db805b880dc43ae01ae20571865c025c402e21e700e71c0ce034e2005d05380138871c60c700871003887ec03ec781ec07e7417620f9c03b10ed8c1b600b6219b104d800d8e1eb00eb1035886ac02ac602b01cb10658812c022c7c01603e620f3103980d9882cc603301d310698814c024c700980f18838c40c6034620a31808c070c4186204300831e00301fd107e881f406f4417a301e80ee8837440ba033a38274007443da20ed0079d81b406b4415a21b9c02d1f87340334409a218d008d10068c3ea0173a0f5103a801cee1d9c1b5105a880d4075441aa302a80ca88254402a03ca3c1ca00ca21a5105280128871460c5004510428801407e4706ce07c881e440b38333b0dc805c880e441b200b23e1990099100c887a403a440d230d48054880a4439201923812402244133a00901f110788c0e2036220b1100ce0f4ef01880e88834440a20322209118044078441c2206101a11c142004221c1106080208c102000221fe107f003f0fe1be00be101f08778037840bc30cf004f0807843dc01dc381b806b8415c202e00ce10270c31c011c200e10fb007b0f03b00db082d843ac01ac2056186580258402c21e600e61c0cc034c20e9d0530034ec04c038c20c6102300430f801807e841f4207a01ba10d4ec174007421da106d002d0e19a00a9d00d087a803a840d430d50014e82a8405403943c1940094208a100500f9083c8607200b21019087480348702900c90804841c400c430d1001108708418400843f00100fe083f040f8037820bc180f0077041b8219c009c1c3d80393a06c10d60056080b061cc00cc10260863002307803007d041e8207401b4105a0c06803a820d41064e0ca0e094001410f208190069060a4002410e20831001107c108000821f8103c00dc082e0603801d8106c081600660704c000c087a041d000d030d40054080a0439001903c110001021f010380058080c061d000d01028086400240700800f0083804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1627051389a426cd3163d0f258a9c4116608430eb5826f278d308010b1e858e41472386984de8260460d31f6b1034c26cc3d653fa98ecd8216c17360c5b061d8781c2f8e09270564878f45322251106298300c19da088c90d4c28cc2d453ea98600832942d4a09af0f17892a43c82085b1f148b2a618b609271288492a63de23e090b644a2a61002163d04c082ccc3d66173304d985ecc16161f6b0470826f416b216789a94c5c244a530af10f788a8025253173b0f2d8f0243c813e298b298766c10b6299105cd8316c142617c704938574c19c60c529214cb2843f5138298b21826f250530c0104e485f645c923b4918e487a142d7217bb0fdd82e6c3f360c3b0bcd82cec15922cf10b644c7263c7a3f610b47875f4190a2389065285a94135e1e2f1064830ec12760b9b04ad8589c144e20489064c3004159216c90f1287bc473213b4999a48fd845d013349860087a142d7217bb0fdd82e6c3f360c3b0bcd885262d923e4984f8879025c930c010f1e8768415920c3b049d82e6c12b61e470b138289c3afa20491824c7a14704120498b4783214471216a50f178ba044a2209e3062948e261802163d0f1e8cfc4170608430b218250c137a156b0eb585ccc11660ccb0f258246c2caa0899065b85a744fe231090ed085e8415920c3b0f1d824ec1736165b04ad8791c2c4e0b070513875f44a22088d06018314a621328091084cb2c47c130c3b049d82e6c12b61627051389444122608529e04c2724159216c90b84833c43f51280984d787ae42f8a17bb04048ea426fe30c3b056449fc6114609cf0b9c8f84267e32bd1065b8edc413b61ddb05cd8316c3b360d3b0b1d89bc27de308790bbc888442e1526f18b8e8300413920ac90b648768459e31e410678893c63e121fa89c78c29e47aa208789878c58f4178623011f3082fac16b222e09db8c24b45da22631053c821e412b224711fc882004155a08ef10688788454e217c504d785ce470412a718b258792c2e6608b305f5875ac714124718f1e8bcc4155a08ef12588253c2e3a3f610ebe830046d621e41053a8228c139e39b104f885b2273630c3b051d82e6c3f360d3b0ead8bf026d631d9b0bcd82e6c3f360c3b0fdd87ae459630a890b8e82b224963163d118082d6417d620b18b998fcc62ad632c09798c2724156216b115c8824442f36085b0fcd8316c3f76173b0b5c82b443f521f910bc8823bc6ca2094e9318c58f416161f0b0b9982acc2ad61feb05d18348c137a15c30ee1823bc129e2fd185568df4610a216b093e8c32b43da20ab095e8c200411321655066585b2c2e660ab3059987c2c14f221d185308558413012ed186008288413420ab10556823bc41a20879058587c2c2e660ab30ab587fac714120d184008b5447142156b0fb585ccc13660b0b0f598f9427aa3174104c04b54610020beb0ff585ccc15660b330f858f94613021741053c4d9461786321111804e94615120ac89528c7bc42d920c21051d8b1463f361d5a9a28c5ccc18d524518b9985acc2ad6081b1c50481463e120ac89fc8cae44193a2c809bc8c7b2c174616b3040d4ae4618020ab10b58826843c8235918ec88d844129d39918f208a6463b36085b05cd8316c2f8e09271348c944410a53a91915082b225523251106294ca4659c2163c9148c59843ac209809648c2e6c18b6162705038a2464a220bd49848c58f419960acb0b99822cc2ad608730ec5826f42d221dc3067c4b4462caa16b30f65494462ca60d3304998574a62233c0106a348446173609da9f08c26bc2fc61fc49b08c2444172235e114504a8462f0a1ec49908cd98419f1221184598762a78231dfd0ebe4b04618b60d469a08c25ec18b60b5a9c08c272413b615db05cd87e6c1a761e7b0fd485f942df12be184ee8346267c31e410ebe8f7863cb6095b0ba34d78611de17eb05e1822cc3b160cf890f0c75f413b62ee185cd8791a6dc309c90b9882c142f2232e1864a87ea245c309bd1e70c5ccc2ad52ce18ab58f28269c30b330b9985eca71c317790fbc82f0c2d2120e1846085a427ec30c0104e48791c1a8e174705cd8316c12b609db061d85cec3cb61e41056485b2417823fa09f30c7de4174636618ec5822cc2fd53a618600827243c8e0d470ba382e6c18b6095b04ed830ec2e761e5b11e04fe8619e239c097d0c30043c7a0c3b051d858ec17361f9b062d8766c1a761e470ead8776c3c821d7d0bfe8bf025d430c8905644da862e66164a9350c2e8c75431dc319604aa862d921e471150c2e6c18753ca18591826f259430b9b069d4d286159224a1858487ea271433c210b1e4a2863b220b9104a7823bc110a23009b90c5de42f8527218400858f43c1a160d1c908240c13020cb504de494863d1a0bcc9c90c58f416661eb30b99826cc10560beb0fb58583417460903057e826f278430ba31610c348c2b8609bc9210c2344704308a304e74a08617361d9a9810c58f42f060c4304de4bf0613921d91061085cc419e20ad10fd448f06159216c90f20833c43b2239c18fd4820642e6131c18f648294c133a159d041e4db06159216c90f848ab062de21fa89960c348c137922c18451834e27983163d04de8340c18f20a790b5283362618325010b0682fb43b692f418f648294c3aa60b5305944ad063d921e9f0bb782ca27a831e3d0ffe877626a830c01152085b242c761e3b062d8596c3bb60b070b5885f0415192a41860082f0410423c418b58886041519344184e485ac415621f910fa887ea240830c011ac082b242c761e3b062d8596c3bb60b0705588568419193581860087a841742298185588323443031ddb062d8341a5d031e3d0fa185d0c3af93a8186008276c18760ab10f5082b2259031d9b042d82e6c18b609db061d85cec159216c904e485ac415620b69040c87ea246030d2d05e182e8a5a030aad0bda82a324a030b2d06a18283252030c0104e482ac42d620cd10b688980617221f911500c790464031fa9042d8f00618b6173a9600c2acc13e53401840087b24166616f304c08587c1651) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ded067a87c32596b230506594d2d63fda2625145a4e2d659aa30b4945acbe54187930b59f9a882d610a20ace9f9ac2e44546a084f139ac58f414a609a51da285ccc16160ccb05f5859e414f20ba30b7e8340c16f209bd0b2a82dac18662fe4951ac7b2413920b830fc88213c134a36790ab582dac2e660ab3185282274109609f30f0382c1c7aaa0b9b0b2d857541a760c27062987ea43ac615e3057482abc165215590b72859c42e8932d58f0388b5650421e409e6ac7fb473292cd5842882b3c109e24550599832cc3d6617330559826cc17d61e9b0fb58d11266ab1d9b067a879027aab0c010f038341c17360c5b0ecd834ec3bb634410f204b9563d920a531312830f454ab0add066e8895616521f530ef9826cc2b35245590e88200270ab39e5100a8f25260ab0b29102acb00416d53f958ee2876125f2b1ec9052985bcc1536229495cac200418c2096104c04f656150e1f9b04834d65649421e4092cacb284770939958f648294c16660cb30b9982acc18d609f30f4d89894187a2295951282ca2792b0bb50fa68321c150e0b9b0fcd8766c1a7615db051d8241c742a17b71dc28f4542d6123158b998fc627a2b0801185282e0c109e1561053082604130a1e8505998b214159d26158b9989212742b09c9064e87c34682a3c15854c87a643f513415860082b242d920ba11f244c05618661654900ac2b542daa3be497f2c2acc6fcb1e9b0fa949f9610661f529df2c5ac42bb61f9b054389e127bcb0a6518724b796130a0acf1a228213a73cb3d6513c24a79616521e710aa44879619120cf50b764bb963f360a3a9b72c20043fda154904a4855c4181209809e72c31ac2e66156b1b3c88c9271cb09490559823ca61cb169d0acc881045d092f658635879ac4ecb17330b59855ac1536081b19024f59613920c87054382e6c3f360d3b0aed828ec120e3b850b5882b543d0a0985041782b3c109e2da5057487ea45f4a17330ab58d9e44f4a3b4497d2c2fac6b4a388493d2c26942d4a17b7055785a747b4b0af10b644b6964b4a35a585c18c2924b4b1ec904e48e21417d617330b798ed14165209a50652821a42f6e0a6f0fd485a742e120ac89252c32541a0938a584a4827a4187930a585da8227415193f258594834441301372584308c8924e4b0c010ef087b843c8133258af882322464b163d0b35879ac156616b30f858206c14f2167905d18b8961a0616fd04de498963fda3a258b2e828f2544b16dd0fa94c89618021ec905f085b842bc217b7042787904113209a50ecd85e6c17361f9b0edd859ec190e0b7b1c2282b3c4f0a0d3105188d26415d238c51b3c855ac16d6173305598332c13e60b290f7285954182a0d0512bc4e316768a1733058582fac14f238850bec82414105d3b458400858f41666156b054d8c8143fd60ab30f85859e414f21d5905ac826043c7209bc9322c31ac3cd617330b59855ac1536081b1a22cd9e4640924458ff6828f2708b085104c2827e42bf215e505ec4be16165237858538855224f0b0bb50fa64ee161392169904cc87ea2470b0c0104ed8576c17361f9b0ecd82a1c3c8221858fda82e443e992e8586008b2046a821e409d42c300417821fc11142c77e43eaa09f89642c5ccc105e248585f58e21617461dc31f824c2162e461f529042ccb042c793f058b1e8294c16461f231d82c26f4560b1f5305b588c1615661e9a9e82c350c109d2d058402879e26a0b1ec90b8c87c64165129058b79827cc3be617330559826cc17d60b6b0acd8c8162c7a0a5305d18770c680b09bd1202c248c3ea5380584008f7e42e660b331afc826043b861e6105d1859e43fd623f9855987c2a7bf30801187c858f26bf308010b1e82ccc2ad6098104de879843c721575053c85c2c3e160c8b045982acc13661dcb0ff5878ac460230c0987cc2c2c17d61679043c82e8c3cc20d030ee18e1a266f30c8b04d9878aa7af308a112804b5e619d21fa89abcc3214109d25798451820ba72f3173306654a5e6107a3179856e82ca242f3161d051e4f9e613221fd0973cc79e42ef136798b1e8210c70513a79845985caa54f30b2904a88260244f334510ab54f1e618ea0a8c963cc31ac48a21e6a923cc779419d13879910882be250f31f6d0eb64c1e61566166a903cc21e41242167897dcc300413920aaf1a94829ba57730c0104e4878f42ca616630f318558c3d5e1e6f175c82b246a5216c8975cc300418760a3b049d82e6c3f36095b0ecd827ec144e1e410bc987bc419aa16c4905cc9ce47e730c3b05cd8791c5d012739860085b244a721e410f78858bc781231111740494e63cb6393984ad85d1c5d013139860087b2414a61e6504b2855943aca1f6706738795c2aae08f7057b825bc2ade1eef0af7877bc2aa62829190c82e0c2d1e0c85184c8db64194a09af17408791c1a8e174705cd8316c12b60c3b14944db6618021e3d196c8b664159132d98600827243c7a0809049688e642d92329905cd8276c2cf609f10f2085e6c10b61e5b0fcd8316c12b60b7b0b9d85d1c3afa1dfd0ffe8e944135e08a304e787a1459020aad04778a9c42f8a39e90b1c820642c6230f10fd48253c2ed20bf897ccc2ccc3d66173304d982fac3ed638a091ccc30043c7a2d99861d828ec17361f9b0ecd8791c3ab61e410ebe8d6443ffa17fd1c4c8308265330c0104e48766c1a762cf09a4cc30044c0209c89c4cc30043b363e48984cc908460922f189f8cc2ccc13012f199e8c82c3419123b19856487e8418760b9b0fad4f46618021e3d1d4082ac417361ddb0f238316c3afa163b068385ff415920ba10f864c866503226e8910cc594c4a220c5304298338c70330a130ae94a06667d22ea0980cc20042f8a164b0f2585ccc11660b0b0f998e3c267d30c3b05cd87d6c48420c89067a87e8273d31fd90b1c8273c61e21e8504a78788c6dc126e98600878f460923f610ebe85a3c16fa0c851f548fea43c8209411aa0878b4155a08ef1084826bc78d236690be287f1410121de312b4c2b2472d30c3b049d82e6c12b6) (ReplayFast.packedGroup 6 0x851045185f3c430624830f1e8830c42463cdd0b98834ec16761f3b058c8775417361f9b0b2d8321c2f8e08470443876346b86081b0b59879ac578521238f1e8276c2bb61ddb05cd87e6c18b617070fc38589c150e08270ec6894446b860beb040d85ccc2d6616f30f358d41457872ebd0ef68a30c7b870c5316e1c7b8c3af935c38b1e878f47e9a0ba3054d8566c1a4609c30b99826cc137a0c6b0ef982df46a0a1d7d1461830f4123a21dc9461c77b46187161304294830e1392163d0f1e8594c57060ba30f118348c138609bd05be875f4190633831dc28f37413b615db05cd87e6c3af617070b1382aec150e1f270582876344a221e55054a832542ba61fa90bae833a4119a166d05e94ae0e619a0bea99c1c34ec16760b9b0fcd8276c16f617310eaa82c126307321d05294860e3c8e0d471741c2e6c18b609db0b9d8f3725507163d14b6859341a461f7d04de4d20e3aea0bcc9241cfd3415361e9b0b9982acc16160cb3135e4dc0e2c7a0a530f118228c2e460d230be7826f411a20b7d18818a40e75da38a09881c30042d3e08511fa682a6c2b36173304d9831ac17d61df305d18d414138639fd110e828f41a76173b0f9d8317417360c5b0b2d8321c10b608870f20876342cea08cc9cfec77b445fa1dd5046a8ee144afa0d3b05cd85c9c55fb0ae3197ec557417a522fd9abe834ec1676173b0f9d822ec17361f9b062d8596c12b60c870be38211c10b60d47044382c9c3b1a2f3c9abecf57441b9257d8600878f42ca61dd50eaa824c4770a0d3b059d85cec3e7608bb05cd87e6c18b6165b04ad8321c2d4e085b06a38221c164e1e410ebe876342ba616750b0985d343c660c5d12dec2374107939bd8ad18577413b61e871f5ec5ab42d612ebd861e8daf619ba26ec935ec58f43e4a0a650fd283194136e1d8f0bd785cbc48aa0a790b3c858e43eb209bc979ec20041802163d0f1e894445a3a2a1d1fa682e8c1536169b0f4d8266c138608a3069185ccc11660ab30b5985f3c137a0b0b0455832cc1a5608d105be85bf43d1a1e410ebe8250413022ddd0f9282994136e1d8f0530859e25bbb08010ec788774179a0d210450831e243bb1e3d046e8584c10a61793044182bb410da0c6d04664f376770a1731048e8b874443a3d5d1fa6883761392159b04d9877cc568208690fd482b44114617ce9eaec7b2414a615c9056e8b2743fda09b705328e9745cbb0b6b055987a6c61093a5d8400858f43c7a0a53045185c8c1a4617cf0fa9826f411a2169b04cd82df47ec208b30b59875f418161fcb0455834ac2c261e8d05e6875d43e4217e9060a858542f5e0a890b9c8aa7615921725114ecd47418753c9d854d8c212593b30cd1a4ec2eac18d6371c9c4ec5fac103608b30b5985eac3cd6371d84ae820f24e3b0bfb1d8ec5fec17361f9b04038789c51212d1d86428763a6a3b0b9b05fd4947614ca16f10b648c47619d20a3b0fcd82aea5c3b35051b0ec77cc1366159b1fa64a8766cf21d8e990ec33743ea5221d8f648272414a608a30b9185f3c3ea60ad1054d8566c3f52173304d9821a418d61df305948f7b615ba0c3c96f6c2fbc3abe0c5f1b768767a53db09c9042885e443f3e0cef0fd44dbb6770a2fd09376c294c75db0beb1576c5ccc569932ed9a82830f245db15c315b64f3b61a820a909676c2fac103617330b5985bcc3cd63505051e4fdb63cba2f9497b6c7754770a0b931db6c88b41a752b6d852182e8a66db1e89069248db62e6617729eb6cd14418792d6d861e828f415ba202c9cb6c5e443f51296d86358c5b62d9a083c90b6c248c13793e6d842585d125cdb0a53054d899b63e461f529d36c775410a52a6d85fc8200c18a5226d842d8796c18b6095b1dd6491b674f20a6a9c36c790450db1d9b042d8796c17360c5b04ad85f1c775b09270ba38eab2675b1d9b042d8796c17360c5b04ad85f1c124e1747058e8eab27d5b3021050e855ac68a20a3c9d56c78f42ca6299112888584c18260c531256c75f4715b0ce30ae94a2b6139216530ad1834ec3d7617bb0ebd8771c2c4e1fa91dc289444192a1731068c8776c3d120c5b0f5c8209c160a21a90429498b613b6167b05fc823542e61222d85cd85f1a785b1f250532831941a6e302d06474a0b6770a17309816c59c41491202d8f648294c3cba22549be6c7e6c3cf527cd8f26875a42b5a15b499e6c7e0c2e4625cc9ee6c567c155a334c9ae6c5ccc769925cd8b1e8294c14863b0498e6c28f417ea3ecd841e85b342c9936cd8f648fd343b9a159b041e826cc12d21df305944d33610021ec90aa8875447e4930cd8b998833615363f4d98428294a5e9b1ec9051e859a42a913b4d85298ad3615361f5299a6cdc9470aa09111a2682b542daa2e4d1a4c88e1415620ad112bc4b936180215810f0e8f55472ea0c010ad0889d442220ab09a26cced42f6e298d1a8285bcc13e61df3042885ccc156609b3056782fac16d6159b19028b794170630e49cc6c7c5417a9298d8600827242e3a390d05678314414a2208d054c87ea41a76173b05cd8316c3c0e085b178687902611b15c104c04823652ea370d1786c33d472e9370d8600827243c821d9b042d82e6c18b60c3b0b9d8943649e20ac89c86c30041392159905c887e4452ea300d16408790475020b9b069d87ea468820b090eed82b2418b6163a9806c7a14109e082f1dfa82e0c4feb0bb505464efd6710a0beb0bf587fac10361733045982acc2d660b8b0b258762c3e161ecb12ba82e6c187616c905648202441ea1559057285a9410f217790bfc8595241eb158515ba8bee4142a1fd9065285f1256eb0a210444829bc142a1fd906528c0624aeb22751cbac2ed43e1929758600827243c0e0b0705cd8596c3b360d3b0f1d8d2843c81227599aa8300278eb2b95163ac2ccc19661eb30b9982acc13660beb0f4d87dac640937b5854685b24776b0b0715dac596c3c7533b5844c8e2d46b6a20b496dac7fb45ca935b59cda89914109d39b585da8ee142d320d3b1a4c82e6c3c0e0c8705a683174147a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f470ebe823d43b05207b86918d6ec1886161d04d585ccc6c352bbb8b1c830e4162923bb8af185e4a7b771de516ddc5e142d8935bb8b1e88b84537539bb84c4857b2537715cb059589caa43770a531c1587d4c3d360ab305b58aaee6cf21596995dc20042c7a342b0ef68e7ac17063dcb0ecc82e642f3208590fd387a5c19ee080f0b078343c1202173d065e8986c5b6a0a1d060e857dc7bb639db0fd2831942eee1d77063b880ec6c36173305858212c14361fb9141dc7e243ec60d44901dc294c2e46202d0fa9858541412169b0be2822cc3c953ddb8529826941686212b06754e76e60b60c5d0b918272414a6202d0fa982ba41536169b0b99822cc1616084b06758286c3c96091b05a187d8c2fc61fb90fc485e241a8a0c250ebb85ddc2bc609130fc98bdb42f8e1fc705cd87e6c1a760abb05dd827ec3b0e1fa90ef282fc448f2159104e282db42f2208750eec4c16e3d9209c9041e8337415ba361b0b9982c2c109615cb0595833ac143615b505a18cfac3f72169b0acd87e242f1208b304d98792c12361df30bf182ca4184a08690bbb8244c7d9a0bc30b3b8b4ac130a0d450ebb8578c2bca1f9317b685f1c104e0b9b062d834ec2c4e0a070fd4894447319361b854d8cfaa4c372feb04a1831da543708e10fdc4c86e2ca61d9b042d82e6c18b617c704938574c4a222452900dc94447ac60c3a97f5c31dc1a8609ad0b0e8c334135533eb85298c87410793deb9f04833225bd70cf505cd8781c111939eb8400858f45256361d1d758f8ac1732179917954ebae3e4a099505ca8f8ac1002163d05cc85e6410b20cf704078583c1a1e0901058085cf4197a236b0ad2831da46d7356b04d2831da5ad708a304bb4d5ae3d920a530f1b881ac2b921e5d041e8337448d6326b1d35c22cc2d361f529935c2dcc3c96091b0f0485f8c2c49246b8bbb82a24122626ab063b481ae3d920b29056e820f414ba33ab0652831da67570a530bbb82a24122626ab1095825cc1096154b050d82dc4174a1f6305a249aae18f216a50430875dc455715f10af18332469570c3b049d82e6c12b6162705138fcae4a2217929795c21e418ed372b845182c524e5715b51f664ecae3be609b30acd8c21246571fa9056885cc25a571f630471876b42dca16449495c294c1616212b8b998f2727c5717231c154b8ae55162a2b0424831242b812a2b8b2a8279412e20d449e15c2ce411122a9c9a15c30f419ba2d6c9c15c294c592629029815c20042cf2087904908df2e16c2098093e5c91542cf227350fac82792479724550b3c4f72e14a60b8319e68a72c5cba367894e5c58f414a61e23045185c8c1a461da316b6877b464962af305be87df411fa177d1da685ccc2b16084b0595826ac7d9a0a5d1016877743ea6169b0f4d8266c11660ab30b598302c1a161e4b048d832cc2f16098b0f3c829dc6095324b85298ac1460413c4b860082724176217b106648325a50970ae50fbc4c12e109e0a670ecb8563c149e1d8f0fc787a3c111e32f30f42820042c3a17e31cf98a1b45c163f0b051082604651627130f878aa2e112208f89945c78f41a76173b045d82e6c18b6095b0be38351c164e20129f85c200418021e4104a08260416a20c090bf487a542c2a1f79054787c3c4e261d91136985ce467052e0b8400830043ca208d10f208250418ea0981060485fa43d2a09950b0a87de4151e1d850f878244c3c8a1d9106478578c2fe20ad90fc98308458a21fc69cf9c20043e4a1fa505478585414120a250bf482c8412712af392d9858f265e70c010b1e878f4109e0a670ac78293c3b1e1f8f0f478223c2bc20be10b7087a141a6e1e4111998766c2f36085b0f2d82e6c3f360c5b04ad876ec2cf61e0704e385f1c10761fbb05bd8211c2d4e173b063d8249c2e8e25111136825542eaa1fa506328eacc3c620ad10ac4886cc3afa0b7d12d9c26f41686156b0b99833aa436708f50b0985c3413da0c6d0ec94eace13921e3d0b298568c160a0d050f5c825e42b7a098305ec8764c15c60a230ae982fe43c66179104ee87ea246673ead050e8f7b4405935338446857743dc60c530fc9834cc3eda1f5d19294d8ce180216530ad1821d43dc623d305cd8766c2f761d7b0ee3879043d721d91058285cc42d461ddb05198316c104e1d9291e9c276c2fb61e070ac385f1c2e62088d0ec985e443b221f6d0ff8875b24da70c010f1e8e24c50da0d3b0b9d822ec3c820b9b062d8256c3b2209db0b3d85f1c1a8e0b270b98875f44a2208d50f6c8a9b25aa709c90f238251c1a8e0b9b0fcd8316c13b609bb0b9d88a4c3f521689068c4c94e3dc61e6c9129c75f410ea088c9629c2b8c68a717c706294914e15c60c529c29c304c2ba5285384688790260a71e471a3182e6c1a6617c7042949e4e1392165318c987ea4452609db0eed82e6c18b6162704138aa4a63271653069d822ec1736095b0be382c9c55272ea30ec94ca4e11120ac89149cee142f2217309649c2dac69270ab31249c7a6c7e993893852985c8c1a461da3138982e3c560a36789389c294c560a09c90b1e878f46cf209bd0fc787a3c16fa3b851da685ccc16562a83101682ba4113a1fa90bc885cc413b61ddb05cd8316c3c8e162704138804e3afa3fe392888c30a5fc730cd06354df8e19ca0bd493f1cf35448aa3ce495f1c30043c7a2d010546832343afa1fb5057a8790253c70b9b0fc34c78e2c261d7c90f1c23d43af93ee39b3c8e58c2ad60b6b0fb585ccc156609b30539827cc3d6631629271c78f42ca61e07058382e6c2cb61e470b138309c3afa2b638ae989444102608529eb1c2e6c2c4d2d63852187e0c137925638fcd82a1a72c7367918348ae5262c723a304184858e180216530ecd87e1c2c4e1e410ae9833d42d120c130af64b18e19ba3b4c9a31c594c3c8e0d4705cd8316c2f8e09271bd14be8e2c7620509bd1c94442ba60c1304294ae8e19321d511ed148e8e699a0c309ed1cfd3415361e9b0b9982acc18d60cb31b668ae5418612ea385718574a6d470851141649a8e543a) (ReplayFast.packedGroup 6 0x16a50652878bc135e15e3048985e4a6fdf0ba315f78efbe1a86168e95f7c2e8c45da252718e08cf325bdf0a530ea982d4c2e2e0837051b82c3c17de0c9f0eaf885bc569e0c0104e48568c2bba0ba310d7821a4192216cf04c28566415c209e10f208766c10b60b9b062d8276c3d0e173b0b5687ea41962296f85688c5be11460c2e90b7c2004180215a30aee8313c1a860ba305f58b3b4435e17330ef687c4419220b330b6782604130a15991cde8288417361d9b0f20827c42d92163b062d8776c130e3ebc94d7c2cac18d631cc90d7c7b2417d6081b0b9985acc2de61e6b14bc4cabe14a6284f17c78754c16a608370f298cd3c685e0b951da782fac2fd61feb040d8b3b42e6608b3055985acc2de61e0b0b9587c2c3cd61d4d041e87cd417ea17f5056e8bd043dca16e5066c859e4189d342f97a7820f415ba27cf0f9a875342e5608b30bf58ed3a4f9f08010f648313c1a860ba305f585fac3fd6081b0b99822cc156616b3059985bcc3e9615730bf987c2c3d9609810594875a43cc21f710b528595414f220cf851c820e416292f4f8f3585acc10363b4f85d18ad3e1a860c4e99a7c2fb4166a0a3d1236875326a9f0c010b298568c15c209e10f208766c10b6286d05cd8316c158e17c704938230c4a2215d30f718e13e182617929427c8bb42e6a17eb1d3c875325f1f252711138b7ec10793b8f86008a1b4696e214891c7cb63c4a4e32ba96c7c290c6b1f2c79195d4963e152e08f70ffb8243c65761e6b0b598206c17460d43063b4aa3e10020a531f8787a04174e0a97047b87fdc121e308f995d884ac18d53f0f9a1382e0c6e2e2e0f1987829942d6d330f9e8788c3e14ca0d369e87c590c7c1e252718e082994112e15a7065b8f72a7c1f0a650fdb4b83e2c7a0a531eeb82af42f461fa3053182d4c1a2e1717041b828dc161e0bef064f8757c2ebe0d3d0f9e8767c3f6e0c4f04a185a744bee286d1392497de100209ad131b822cc3e6608730f7985a2c3b160c4b0ba58772c2e563db717a082b74107a0c6b0b35879ac12d61733055985acc1366090b0f85859cc139608a30f3c889dc130215b505a8875347fae0a91101b856642d5e3a778af1857c4696e16c8913bc2004140237d7103b8753411820d41066089eda40ef080104e087d043d8227b786a287ee413ca0d390b0a859527b6f080104e4821a47e6e1f110ea6827043d820d450b578578c2be234b70b648775415323cb786298b2de76da1fa89a5bc30ec12760b9b04ad8589c144e2a909f9bc200418021ec904c0856d414421d4d0648831a43cd216cf04a285abc2b3215e50af1857c47aae3f170b64498de2b560a6b10bc4a8de13920ae90acc8c0dc2cde2c271658833c448520c3a981bc28e45fad20378aac8a12a7faf2b9504184bf5e2c2a1fc49bebc200411222a8b15ebc27043a9933d78f728324419f13dd7946b85e0c18862ad71293828f42fda163d1113826f46b76156b1913899ea55af096f0b0f8afec1656172b0b99822cc14d6361a946bcc65c6382083d051e8337478ae3a5715fd85cac116615ab1b3d4f55e3de20ad904e285b245dca09fa94abc781c2f8e0b2704468944419da0852932bc316c3bb53a579b3c8a95e2ad6173304d58d9ea78af163d1bcb8b65c4bf60acb045985cac7d9a0d230fbe8abca6f2f163d059e822f457f60b430b95822cc15d52d9790dd820046576160104d6881ea632f163d0529831ac14d6096b0b99822cc13660a9b0b958272c57f625fb129385c8c3efa164d0b4687d4a7e2f22d5061d4bc5e3d5a1fac9b8bc20043e4a0b951db3858043c020d01130b8c45c3d6a16430b478a49a622f163d1113899ec4162296c9b0bce9e42fd526178b1e8294c2f460b5305f78757c2ebe0d3d0f9e8767c3f6e2ba70b4e826b4100238a7045987bcc2fe6168b0ec585cac7dce083d1f6682b7415821ec10eb48bd027dcf166b055985bac168616a5065282ee4114616af0b37830bc3cf215f10b8a8aa2c17c215990f4285b3c6b4e16c89db3c20042c7a09ad1c53822cc3e6608730ec58772c2e561d6b0b4d8c9ec57f629a70bd185c5c106e0a37058782fbc193e1d5f0baf834f43e7a1d9f0fdb826042b6a0c9d05108ce9c574f15a506274ce9e7d9a166b055985bac7e4d35a78af2830ec5922163a94d3c7b242c7a0a53104287df411fa1d4d0b2685a342e461f530eb285f243ef217d105484e29e2b560a6b051e87c4c2c393f2785a18a1b42d4a0ca5139285abc2cde232786008a1b4584e1ef10f204949e2c7a20b106354a49e4c4e164d0b95822cc14d631c114e54989e14a6168d10958a5b2644f173314b64889e2c7a20b105954b09e15123dea9a13c20043d92163d052982e8c17d617eb0ff58206c18361733045982acc2d6609b3059985bcc2c960cab0ab58786c153608730ab985fcc3b160c4b0ee585cac3d5608eb0ea5876ac3e361ecb0f35879cc6382083d051e8337415ba1ded193d8348c53f62bfb1b4382654172a29870ab2875943cae15ef0be482604137a1ead12c385fb4156a17e30ea6859343d9a3f870fd6857f4188a1d709fc3c20042c7a1efd0bb187de41522083104908ae543c42162505d24961e2c3a15a50b474a61e2c7a09ad1c15834f44e552e87841b8bd026d0f25fb16fd8244414a620070fa98200418021ec90b1e8294c2f461fa306318298c2e2e0837051b82c3c17de0c9f0eaf85d7c3b3e1fb717a0826043cd20c91063482994144209450b6787eb42d5e0be10acc8261474c20d3517408a1b43c820ad915284801e2c7a0a530b0e8d7ec3f46086306494afee1002163d0fea830d42c992dfb8b66855326bf721bb1cf5497ee3d923afb05294a7ee10021ec90529878041a022f7b197d8ebee3cca09650b2a4cbee3d92163d05298e7ac16521fa3043187c4419261d4d0b5a858725ef708010f6482e545af60b290f88875a43d821d4c96bdc20042c7a15ef04de87ad43a9a0cc10afe85c4c6cf709ad0b0e499ee1002164d05608553264f708010f6487f841822154c9a3dc78f43c8e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x267b0eee8552411821ec104a650c463c7a083d061e82f34109a178d3c0883054160a17d90fdc85d642d5e15e305ef85ffc3bfe09ff057f87dfc3afe1e7f053f821fc2f7e1dbf3e08821d43afa1e471a3182e6c1a663452be08c22342dbe1e070f5f82e6c197e08fb0bc282b7af0231655133f8b8aad0231e3d0ebd82dec17361f9b0f038251c44a55fe1b87083002dfc31e3d0fc98214c15c61ee312888d18c3c4e1d7d0fcd823d4f14153e1856e85854141208250b2585ccc2ee6158b042582d2c19964a60bcf0c2fac2fd61feb040d85ccc11660ab30b5985bcc3b160c4b0ba5823cc3d962f41056e92982f5c315c5048985c5491c20b8305d182fac435e1733059985bcc1016090b054587cac48aa2f410f3c82b74b14148e1b2b098382e1c315e10b7087902c1c31ec9059485bcc3de6173304598332c11960b150f118595419ca4b60b5b0c297448894b61b95085f1c104e0b9b062d834ec2c4e0a07128887a14770a0bd4b2b0c2ba415ba083d062e82974ff4217330bb98562c10960b4b066582fac17460b830f118a1b494c2166f2d30c244c2e2a4da0a530c20042c2a0a090b2a820943c96094b045982acc3e66168b0505891543cf217e9052482d441302267f0460823e454557fa185998202c12160a8b0b2587cac48aa1e7939d0859bc2c2a4ba1850482092e74315c5048985c54b1420b8314368788c9b430c0104e4878f4e54217c70fe382e6c3f360d3b0f238761c3f5246a10b9c82ce43afa1e410f71821d43be20b6ca350d088468f60bf10af1821d416d972a18f1e87e4c10a60ae30f718944468c61e270ebe87e6c11ea17393c50c231c3b0558a1840082e8c2fd61feb045982acc2ae61d8b047987c2c2cf20a7904ac85f641a720a2105008228416a2172105e685fa41492084d0f4a823c43d0a0cf92a90c7e14ca4316cf211082e6c2cf609c70be39d8845d02094705a39f8863f36165b0bfd85becb841762186008568c50da1f9304298790415c61ee3066a8764414460bf8a110c23ec17f65c2185c282492d8431ec9050e8769415260b1b0f8d85ccc156616f30b35830f4147a0add0f2e82ca2ff831ec905298a4fc133a0a5d0f2e9e704e78217a30fdb8f83c810251c0b9e0dd704fb820a65204092302fb8308970ad3832dc2d6e4880bae0c2c5c186e1def044f92202f3831e170beb87bbc163e175f24405470691820d170b8b820dc146e0b0f05f78327c3abe1d9f064e905041392650105c18ba0417461e4706a382fac17360c5b0b99830ec2e7616f323a08bd042d920ae91560523068a827b412060832742edd40c197f1832743bce1fef066b8caeaee830c170aeb8787c657547419e0a82722f6830b1331a0859942ade0aef24a085dbac68378813aa090904182e15d70f0f92202ea8308e704ab875bc910145418bd385a5c15ee09f724405250684820ce70aab9b904828327250f2d8e4e4fb016e41b28082e0c5d020ba30f238351c10360b9b062d85acc2f8e09270f658887a84835d8133c096104a88209a704f392202a8832fe3328087ac43eae32baac20c2e0c17460beb0ff58206c2e660ab30b5982a6c3b561e6b18c18587418796781840082204190217e10f5392e06ca020b831f1554e062ca60a2705938ad8afb0362810f1e57606eb02568105f08779aeb031e3d0f588269c19ae27250ecd8216c3cb60b9b062d8256c2f8e09270ba3894445d022b3ebb40c2c44186156818f1e8bf8c657609e70fab87fbcae02272505c198a063b361e5b190d8a6441736095b04998204c2f8e17471ee15e2062faa1ee70bab922065fc632bab840c9c943cb639391436502067c7e7b0104b787c7cae02770186a18263aae030a5305d1884ac17d57b018b1e8294c44fe16bd0bd182d4c1a2e083705f78757c2ebe1f3d054e8ad3c880165018f1e9980415321f09194f82b243dc60ae3061d824ec68c60b9b04ad875f42c4e0a271ff15980613921e3d260087b8c15c6328b1a3187ea43afa1e990b788584c72d216c8a600c2724653e1dd50f4c8f2da88031ec905d182fac2fd61feb040d85ccc11660ab30b5982ccc2de6090b0f9585d2c3e160a2b0f6582ca415ba38ff04308313c1002317f04c08f5fc194a16a50b3785abc65ff0a890489857c42bc634ab127fc5664119138ff84008313c62fe098105b08f5fc194a16a50b3785abc1512091311554f5fe60560a79133f859542c2a0915069c4c5fe12ea1e6105a8894042f1a0bcc933fc75642eb209e4953fc229415ca1654913fc294c70fe0ba7054b823dc611d387f8f648fefc3c5233cd1f154fefe6b7e3dbf15df8599415de39be95dfc8e3c12ae15d71cdf4f6fe186e1def11c74d6fe2fae1eef11c74e6fe13922d3f06738555c153a168f1bf78206c2d661ecb12fd85a94194a1e2f04d78578c2be2091305448d2ac11921dd5054c87a64596e1792959fc214c64360c5304098b70a5a7f2b8315f74d4fe695608c8929fcd4742f8d393f84f285952527f2a8f0afa8b8fc4c7d3e3f8fdb8af7a5c7f3e0f05328af7a4c7f163d161f82af42d7a0d171a6f87eda587f2bdf13ef8afec2e5608b3053585fac147a0ba30ffa8977a4fbf3adf05d38963a57bf1e37044b8569c196e1db70b5b88e3a4bbf08010b1e87f54106a2bfb0b95822cc1856250104c74eb7e10021ec91a6f87f8464f6284f11134d37e655e091116f78bc7c673e166506738795c2aae156f05778e57c103616b30f35828f43bda3b1f132f4e57e2c7a0ba311768a6bc3f0622e0972fc316c2e761fa8932fcdfbc2d1e081b0b5987b2c4bf616a50652878bc135e15f10544833241876093b05cd8256c2c4e0a27110f4ce7e57de081b0b59879ac638236bd041e4e67e3c7a16530ad18771c2c4e0aa70ae98304c3c66170304d14ca7e696e2ea11dc74f27e2ca61e4706a382e6c18b617c7049389444709e15d2978fc5a5c15ee0c0f11c74ec7e18020ae104f0879043b36085b05cd8316c2f8e09271bf78206c2d661ecb0f358c704147a1ded11c78887e3dde1def0b47897ec4a22) (ReplayFast.packedGroup 6 0xbe10ac2822bc2fc623270fe2821bab0d33021040e85fb41886156b111385ccc4cf6164d0ae5856d29f53163d05f585fac2e6608b30545855ac10e61d8b0b95899ec2a9a164d05488228c3cf21f7904fe8cb02ab5341a92b80596a6793e2e80a2d4c5b2415921ef134d4c32243c8149a986009f604ee526500b0d4c2f84ca0141a9be549b4a4a9515ea9bd5499aa4a95208e7060b90aa2cd5309570aeb90aa2f5531ec90b1e8294c133a159d0ece975242fb942a9b5249b2a2f953327b186682caad95354a9044b82994895154a98f64992a66c3a0b28a254c7ac4134e16970bab8225cbe520cd705f085a7497017f2985c199402be532c932b8093ca65ac6163cbb94c278415c21e40b394c20043d927fc12684934a4150216810514858a4fa51432984d28565afa536d291f15574a660f208f2b694cb24c55754d29840087b24bf920bc90be487f243cba5e290f4092202e2530ce10aa4544a63e4a0c650ebb859c42c895e29b9148caecac520b83163c558a62c7a32bb11c78949c58f21f7d0b218a49ae4532fe315fd820f416560cdd1ae6570a62ca61d9b042d82e6c18b617c704938e14c3b255829869d8ca2c173608750f038561c2c8e17c71a9957f2610021ec90b1e8294cdc925b490bea87f54106a0c350f5e85b9c13ce1f5704fb825bc3ade161f0f0f82c7c113e0d010b8082cf4117a2fe330448d0ac18ba1ded050e830743bba57010ff782e0c50da1e23045185c8c3b9e202d0fa982ba41536169b0f4d85ccc11660ab30fd98332c16560ceb0f25822ac1236178b04a682d0c179a17e304d2857a43aa216e90b2a82a4415ca15850412969843b5d5b498f64858f414a6454904ce876743fee31c12ea4cb1e414d62527045987df42e56164ca2a4d2524174e08f724405a526154a5388a4a4d79243ece168f04d29cc2479c24308af24da92491016e49840087b243e4a52490440832043c5209293524c319c592636791f15549268b127389218485ccc2de6080b04858592c2ad61e1b24249c12411ee73090b47521263f4a086eb824c7b2416520add195d879ac2d66081b05d18228c2e460d232dc487e942eed5b8998108d9e43fc639f2b9c4c7e943b5d5389840087b242c7a1799042c823dc3fee0b290b0a828242f894589840083194a3121e81047b87fdc91015189a784820042c7a0a530fea830d412de161f068085c041a5e2fe31a15982243bba1723101687d4c2c2a0a09054d85a6c2e6608b30fd98332c16560c0b0b2a825342fd20ae50ea882a42c1132bfb041e82cac15ba17331a0053c26861217330599855acd612178f0b4792202d613245531849cc264bf636791bc858c2679ca6d08a184c332c18d625fb3684cc70465754d09840087b242c7a0a53055e85af42f461fa304318318c14c61d5305a98345c2e2e0837051b82c3c17de0c9f0eaf85d7c1a7a1f3d0f299b084ebe21f25063287e94189e16af0b378228cafe253e1059485bcc3de609f30b99822cc1566084b0f25832cce922098104b885d641a8957f18400879742dca167104a28212c14961733055982ccc2c961ff33a48875a43e220980baf8dfbc4183a3b4f05f58206c59da17330b59879742de61e6b1ef68bd02fde308010f64827243b3e69510ae4821a43cba4571044e98dc417062e8105d18313c128e0d4705f585fac3fd6081b04d287e6c18b61733045982acc2d6617fb0b9d82ccc2e561f0b0f3587ea448aa1679053c85f6496e2166f203887c4457ad4b71848987c543d121724b1b8df604bae209a50627575c6cae20c4eb6b8c791c68c60b9b06998b14acae35fe128b8515c63fda1e71131282eb414d608b30f55545c6135a7d813be8859bc11460c2f0600827243c7a7eb10b0995ec4173616db04ed8781ca662083d046e901c412821e41067a822343d0a08d1043a8ca2c3afa1fa91dc2832542e622d530b28501c6100229bb0b9982ccc2c9677b1ba4882602af630c0104e4878f41a761e470b1387ea43afa25110f71821d418a61fc7061387e6c2cb61d8705838223419ea08ed0fb6879043ada1e85056882f0451597eb1840083004139217df0fff8788cc8620b9b069d85eec11f617070b1382a9c3f52178504c689444192a0adf042987cfc184e0abf0b2d82c1ca662083d04e6984c42b7e09bf0b5f87b7c117e08f5067a82cfc3d721e41049f8250419be29bb051c88c52a66308010600831ac14d61733045982ccc2c96172b3a488260412821f110f208753419ea0d350446584c62ca608dd0b66878cc13be15d305df82b8c3f7e0bdf063f82ffc2cfe15ff04bf87bfc16fe0cff047f85dfc2dfe157f0eef8774c2bbd64318600878f43c0e17c70fc99bf8415c61ee31a31875f411ea1f39044693f4618ea1e40bbe8c5714122670d1041e82374d3a2316eb5e8c27241a7617bb05fd87e1c3f521e890b92857b411ea0cf50b5c5574613920b55044a87c5463261fa8b4e8c5c543c4671d18600827243c7a1653395085f1c3f8e0b9b0fcd834ec11f60bfb0f238589c154e09fb0fd4894443c661e890ae985c941a4a0ae30b9c82ce4170a1d7d0f2082f9413b217f104e25c34618d60a6b04b585ccc116609b3054587d2c3b1609cb0f118228c185e1e79058a85c54e54233d70b2a85f1c104e16cf067282e6c18b61685069d8589c140e3b8514485a546d0a20c6b0b35879ac2e660ab30b5985bcc2dd6081b17a082e8c15d20b8305a18788c114609a5061794f842cde1715044e9f604d8a309c904899ca8496c24da10be3823a448515851869d87ea2d0a30801060087b243c7a0b1d0451830bc189e09a535b09eb842cde79e105d182e0c3c46286d29f082ca42de61ef304f9857cc2e6608b3055985acc2b660a730bb982c2c2b16084b05a58332c16560c730f2587f2c11560cb304c5891543cf25fe10faf87f7c107e749104c0825043c8264910ade8584c3e726fe111168d1eae9230a390b0483092c92308010510833d413021d750f6f9da042ea21e8504688237c187e0a3f0b1f878fc1a7e173f340890c442d9a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65c50b378244c2e2a71d1395093684143209dd0be387f1c17361f9b05fd8589c3b0e1f270692894442ba60b6d0fa282f4acb8b08010fe2820942c1209810eac824e2e38b08010f6482724c28a2e810434855a4189e094706a38595457a21f9b062d8332c159616cb0f6585f642ff6173b0b99822cc156616b30fd482ccc2c9609eb0f858206c96e2245505d1859bc2cf217c33a488756413014f458635829ac3cd6096b0b99822cc2d6609b30b79827ac103609cb17a082e8c2caa1ee50be1535163d9215c9056e9851418d60a6b0f3585ccc116616b3059995112c28b083d061e87fb412ba389d1a4e85eac10d60ba30b99822cc2d660b33062785c2c15961deb122a859542f860b790b3c531162cde171524225511613d6081b05d185f0c970a4045062752116107a0c5d04898a1b49b4140458b35879ac12d60ab30b59826cc3e16081b04e5859e417460b790b2a52e1648aa0c4eb9c2c25e43c0953858f6482e34ed3209c305e185b3cc60a0c1d39428572415ba0c3d0635829ac2cd6096b0b99822cc156609b305998242c2e961f0b04e585954189e08010fb095be47afe0980b942c2004910a097504e6830f418d6166b0b9982acc166616f30479826045e821d611bc25221610026b050b9982ccc2de62f410f2e828f42cd60ab30515820342c1a1f352d82c598413016b058415831ac101a0c4d051e58c163b3e63390627974163d9209853e7c82ba42b920add2d028915416661f330b99822cc18d61e4b041e830f4974208a3062e877b43c46166f143696984185d5a05b40285954199609cb0b99826cc2c96096b061e8788c11461ded3ec0830bc9742166f0b8a9b142d00b08012b7c96fe41616170b0f8585ccc11660ab305998312c2e9616cb04c0899fc54555bf98400829e42cf279f90b9982ccc121609810b60899fc2e9608b30fb982924141222c0bcfcc20042ee60b4b04f2899fc148a09810451829243e660a0904598342c1a7156f9860482d442fd2080b0b9985dcc16160b4b0524859e485f30a4504f25f3e6100276b9067295de45e8216f304f985ccc15661773058582d2c196609e5122a829e42cf20a45133f82924eef3172104c055de618021ec904e4821a43cba4571053485b943cd216af044e9f6042bc65fe12e3c9a1e42e161f0b0445822cc156616b30ee585cac2cd60cf3041e8292411ba16cd045182024b0521e4d061787ea41a6a15b5064a82b4412820d190f208b7ac3d755c798ab089154166617330ae582cac18d615b518b687932d0f30a790b3c85f6412b26bb90b9993ee411466fb9b1dc830ba9f730801050085c8419b20a490f05822cc3ee56bb984008582c16560c6b24ec58ee610020c0105998242c2c960981069c825042b8a08250f208202411a20cf50fd087d6c11b60b9b0fcd87bec19f6178505625dae6180209c90b2a8af44c6b20ccb0b658272c2fb208690f2e85ccc156609b3059987c2c12d6089d3ec0891542cf2083d2ff0825643c4608a3046e830bcb0521fa9064a82b44160a1d7b0fbd82e6c2cb6262d0add876441a3216890f2058ce61392174317408313c3c8e094706a382d1c2e8e0b9b0fcd8316c2cb6095b04ed859ec3df60807046d87eec16f6173b063d8249c2df61e5b12889076419ca5439057487ea4c47309852ff088a4c2f220bd50afc828142af15439860082724130a5fe105ea94f645e8208690b7287ea42d5e1f15060c832542c3215e30bc282ae42af20ab10b628ea14161a73d98fd087902a7b309c90b79827cc2e660ab30585832cc48aa08a30b3c830bc12b20c951cb682fe293b3083d066c85b3413821e4ca0ecc27242caa2bd1066585b2c2fb21733055982ccc2de61f0b122a859e43c4608a304ac830bc2d0a44d917a0821a43f520c95056882c1289b309c9057487ea42fca179105fc5c3661002317f18158260412b217410bac829e42d5e0d390af2857c42bc6082504e282024e6b309fb177282322c6b32f410b7987bcc13e61733045982acc12e6160b05858212c1996082b05b98342c3c960cb30b2a822643f6e765905c197062ecb31e2304518f83c185e7799362c8767c189e08013e2c8260412ea4d98be2cc200414025b98b62cc300417c2169d17408791c128e0d471fb082e6c3f360c5b04688276c18760b7b0b9d82b243b4236e0bbccc2004a7320a0106279d064b7330b61053c834e43c120824a9ccc2004130259990ecf825d4189e4d99a74c8798419b2160d04a282fb416e1599985f085a74189e4e99066c8251418e22c270b37828e43f894e99903c82002ed336729058c85c643e320899064c876543f2a0c552b8c82e8c17d617330b799d2641a2e2e86ba4cc2004b132088106408785cf0315899a84c82a5c11ee1ff71a825426610024f1905ab825bc1a0217011a0053c66a8321eef3c0c55c6617067d190b328339c2aae0af70ab782bbc3dde1def2e74832dafa330a53228c82e9c152e1ff704878ecac6a09451984009d8642dce0b570b0f87c7c1a0217011a0085ccc16562bfb270cc5c8c40597619a30c8785c1a2e7818a30cd50642f461717051b82c3c17de0c9f0eaf85d7c3f6e5c199f078313c1a867419aa748767aa83378190beb8597ca9517819a80c82c5c186e1def0aaf952a2a03364e90b3287d9c19ce1e570aab82bdc2ade0aef065b973a417462f9905f585fac3fd61733045982acc2ad6172b0f85828ac14ca49e905f085c74d3d21743189c5a7a6c35249e98bb785a3c1002163d18159eba413021e6104ba829e44a021e390b9a826f2f5d3080105b087cd419821e0d05ee87532c5d30c0104f082b8470d95ce985c18299477de176f2a74c5a74c35164e98f648294cbd521ded05ee956a43d3a1d9d040b8285c13ae1dd7060785bbc123e09530edb93ea417460b8304518348cb0d20a653eb48d9e42f1d7d698400858f42ad61d6b05b585dac3ed61733045982acc2d6609b30fd98562c16560ceb0f258246c3d161f8b0f59899ec2a9a164d0f3c8260415221f7d05fa87de414420b430f4f856e42ab2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ef50bf285e444a39698d8b0a859bce31b0a8904899af9415920c3b05cd823ec17f6768d85c283492ad1b6d0d056e820f418d60a6b0b3585ccc11660ab305998242c3c160c4b0f8582614be1a0b83203a830543d2a09150f11987d4185e16c9362c830ecdfea163aaf86c2004861a40750f4a824542c2a166f0627829e41a720a0127f28251418e22c26a186c313c1a8661a90ecf5b436ea1a7f29203a5d436182a1e953886594361a7608bb194582e6c12b60a7514ab5c436135a7c0d0635829ac2e6608b30b798312c5e8261f5043485b2418767b7505cd8791c5d0208a3061785a14bde97c0d841e828f411ba650105c182614f7ea17330425826acc3ea161d0b64857d411460c3b0b1d830bcdfeb0b9b062d97bd42c4e0a070bf28a242f7eb0b330b7987d2c5e820869317a822cc189661f50b64830ec2c760b9b062d8791c2c4e0a0717408944417aa5ef528fac7f94733d61f58638857c4128a16aeaf7ac27242b4615dd061d858ec17360c5b069d8776c130e1fa90b5682b44156162f5840085c2c18562637045182734162a0a0d0f9a82604189e0a39053c5a3d63f520d3b0b9d822ec17360c5b04ad85f1c1a8e0b273bbac944418a61ee30571975d2f6eb1e3d061d824ec696e0b9b04ad87b8c15c61e472ebad4e043af96d75b5f285aba9aeb1ec9041e827a4104a166f35f2929d2b2eb1e4534bac25142d820b70b8bac5ccc16655175857083004139209e10f208766c10b60b9b062d832ec2e761fa90b789b6d2d4eb085b0f20529d63d92165304f4820942cde0a89048982b24187634ab05cd82b8c11f60bfb0b138574c170a08950692541d63dca1654b03ac79846f95407585669da6413860bc30b6787c749b6a0c4eb3dac5ccc14e61dcd041856ed6139216c9061d828ec17361f9b069d82aec3f526db58bc8833a29b6b0c010f6482724ec6a0b330f99832cc2e6608b30559825cc1616084b05a58332c10560c6b06858792c115609f30b2a833943c4608a3061785a142b326e3505748572415ba09e5061e820f43f0a0a5d0fc6900543b3e317f219a859e414f20959069c8209410125b35046482b2413e216f105708a802b66b0c3b051d82e6c3f360d3b0f3d91362866b1ec9043082d843bea650105b882f341a8a16e904ac820942cde0a89048985c54159274951e1585ce45f416e3597a087974ac2976358f6494e5415d215c9056e85664fdaa1f850af29a754bfaa1d9f2a1a821842be261a91f9c85b22a86b1679321ac2564886b15f10af1827143df609fb05cd87e6c3b360a3b139285b22bfab53d50b2a827941696174b0b99822cc1216164b0f95830ac14d679d4a9eac332c2d9609cb0b9982acc1366090b0b2587cac1456096b3ceac20f4114670d8b4eac5c2c3e1608b3055985d2c2d96393ebf6ac2004180209c90b579355419ca7e55058585c2c3e160c8b0b99822cc156609b3040587cac1896166b0f15820f4189a1e23045182614185e40150ecf8c5fc130209410bac82d841a8a25010638857342fd208090464830ec2c760b9b062d8766c1a761ddb0f2087ea415c208d11149535562caa0acb04e5822cc136615730625825ac3c8a0945041e85d6414ba0b70bf2ac2004c0aa1d9f292a826042eb216790430826143c4608a306179b164ca015255851082d4410020c013bca829e410c21e210bf48261474c20a0b174082acc50da094b151b87902c0ab0801181585d6413021e61053c9de562fb20839051c830bc2cde168505448244c2e2a7494a9cad92545e8216f30f7985ccc11660b0b05a58332c16e61e4b0b2a8339413ca08a30fc2830bc2d0a159904009cf942cde0a89048985c54e92a17d90b9c82ce414f208793ff28218412b2098105648be843cc221090ecf5d2562e4a3b1d2110592563cba58950acc95852b12b1ec90b2a8332c159616cb04e585ccc11660ab304d9875cc2c9617f306258772c2e561f0b04b5828f4107a08a30b66830bce7ca166f05448244c2e2a159935f285abc3c8a09450bac831c418d208c913e687934187617f505cd829e42fb24220ab0ac20043d9216e50f3485abca02a17330bd9829cc16160b2b06359aee4147a083d0b66877343c9a1fd10627859e49d3217f50fa082382a02b1d730b2599f92802b6c5930d45ff9610020a790ba0821e29fcb080104c0833649d3167e58f8e8313ce7ca5be58b379af962be215e321f25cf963f8a0825051c8782287cb0a8904898d4fabbcb5385062f935149e8a4325046e965943b3e7ae517a085bcc13e61733055982c2c19961eeb05f5832cc2caa0ba30be182de4c6497ae584348787485ca1ee520728595472f20b32a172c5b3ca8ca1655067285b942d5e15e338328ba043c8e3c9f05cd855741a660c230b9382f4a81cb09c90f7285954199616cb0b9982acc1216164b0f858228ce0ca2e8106278251c1a8e2bd111e587e6c18b617d932e285fec2e76166f3cb2d2dc43f515965840087b24183a0a3d2332855a42caa0ccb0b6585ccc15660b33047988a445e99466584008bd042de609f30b9982acc10560bab065982574139a080d0b06822d4b6095465856587b2c88cb08b30b59827ac103648658be182e8ae0cb0b1d143697c942e660b330b798242c2c962f41043493294189e1ec9122a986943fd6081b055985acc3e161ecb11e5829e42caa09590bec8339414d216e527dc85abc2bc608a32ff09bee2c34b1ec905d185f0c114609eb0617822cc2e160acb11e5829e42caa09590bec8339414d216e52ff093ee42d5e15e331dc532963dca16550b6582acc3e161e230451830bc189e23cb32e2859bc1226171538e857c9616160ccb0f7582fac2caa0ba30be187b9416f22f4104f982acc1966632591e58313a864b1ec9041e830f418ba1ded0ff6830743b3e0bb538e28a1b4824a173306658d274c24b15690b2a504963d9209c90b2982ccc2de6090b05458592c5e8208690ab4859a412d21655056587b2c116616b30ec58312c13d6081b04a282e8c2d5e09c30be18788c114615e30617879e42ef2) (ReplayFast.packedGroup 6 0x61f5235e58df63d9215e90f74832843e3a0975370e5d5f610021ec90b1e8294c2fb20d030602991f42cf20b0b0b8585ccc116616f3048582a2c12561f2b054d8762c13d61f53069e9b1f45e82161505f4857a41a7208a13d1e5b1f63d921e5d04b4996b42f85647d840087b242c7a0a5304ac85bf499ba17a30fd18218c14c61717051b82c3c17de0c9f0eaf85d7c8fba1fb72c9e902f4f57a0b29043487974dd7a17330599826042eb21d590b5785f0c10ca15f104f5857ac11660ab30b8d8292c19260a9d3ff65baf610960b1b30fa8324c7c1e46bd854e9b072f57b080104e485bcc13e6173305598212c16360cb30649826047c1e17590eac856643e3a16af0b679f2b42bca61f528ba85ca4d83940bd840087b2415d2161505f4859bc1a7217a504858342c2e6608b3063582c6c3e660c3d0649826043bda17590eac856642d5e16cf3e5685794a2e9593d840087b2414020a39045082c842cde17a52a1e8572417d26a3d0b99824ac3e567a3d85e687e343d196a3d8415831ac16360c3d0649877b49c3a1d9f05f689404189a349caa1ec7b24419e1f4b046585ccc116615cb041582c6c3de60c930594859743cba1f1d0eda93874141a1d9ea3eec20043d9264dd2b6e82ca43cba166930ee85f0c3ab265dd0b908833c1492236d0fa55977610020981059987ccc2e6608b30bb982dcc8ed961dd8f75827ac2e6608b30eb987d2c3ee6609cab6ec20042de61ef304f985ccc11660ab30bb982dcc11960cb31067826042d82476ca66ec58f4760a0a52aa6ec2acc16d564dd840087b242b92161505f4857a43dd2555d045098d743fda525d1c1585e8c2e2e0a37058782fbc193e1d5f0baf830bc2cde1fa53eae58d7612925d29061e5f5763bda1fed060e8767c1226415caaaec20041a72090b068585ccc116617730f99829242d820980a0aec200414420a0104509497446021f8d0b6785a14d4ba5c5cad2ed297414e56a5d8b05929762e661f2b05e654976693a1733049587cac4a415c5d85c688c04aa420cd8ba2ec20043d92163d05f585fac3fd6081b0b99822cc156616b30599875cc2de6090b0fa587cac2ae617f306258772c2f5608f30f85828ac3e361e6b0b3c829e463820b9904ac85f64b6da40ed378e92db4ce3a3b4d0bd185c5c146e0b0f05f78327c3abe175f0f9e87edcc13a15c9048a8585417d21ee91b7282574185e0d390b37830f414920b8d0f428288414021fa50ef68307411e21d9f0fc28556412266520b04ec7b24165220cf0b3491db2de3b1d8932f6877b4863a3b4cb38ec20043d92083d05f482ca4419e09810b60833043ad1431d8b1e8294c2f461fa304318298c2e2e0837051b82c3c17de0c9f0eaf85d7c1a7a1f3d06498f83cac3a6e1d8ecf938762b320be13e56558763d920bed30fa9f0742b9209150b0a82fa4713a0d3918bf820f2f83b2f4104349b076180209c90acc9f2b415c209e10f208766c10b60b9b062d830ec2e7624f104645ffb610020c010f64859a4128a16af0acc8578cd7ca7cad0b3782b8413c20a390f20826043b361d5905cd85b3c3df615e504e2597b610021ec90b1e8294c187a0a3d05f48aeec769a17a30fd18218c14c61717041b828dc161e0bef064f8757c2ebe0d3d17a087a4c3cba165d1f0782a742b327cad05f09e6b43b3d64ed84ed8776c17360c5b0ecd834ec2c760d0705328e85281db0d1713765fdb62c4e1fc71f955bdb6155a0be10b6485ac4cedb26570b1d51db614920bc5068456db614a61e53106652db610021ec904d8856c414920896beb6c2b24781208890f20535b617c20cd6bab6c20043d92163d05cc8f394137a083d0ab5875ac16d61f6b0f2e85ccc11660ab304d982c2c16960ccb0605827cc3d660a790b2a82ca44cfe0981059085c842fd15c6d8400858f417d61feb0b9982acc2ad61f0b04de82e642cf1486d8edd859ec17b20bf8b036c272411920c3b051d82e6c3f360d3b055d8b5e2cf5b163d0529855ac15361f5312fd9cc242d9616fd055987c2c2cf15dad8b1e88b84f1594dad8b9982a6aeb5b1679157682c2acb5b2d050bbc516b6151241acbcd6c783413821db4b4d6c20042ae60c4b2cba546b62ab20ae50f22506b63baa1d5523a0834ec1676173b05cd87e6c18b617c70bfd82bec955b0913069285e4c2bc60b84a156c320c3af97cada4269940417065ccd17408767c189e09ad3f965e2b616160ccb0f7582fac2cf2165505d182de42f857f2dad66830ec14760b9b0fcd8766c3eb60d3b0f5d823ec2c4e09fb24e685ccc16661d730b798592c12561f2b0f469a4b2aa5b0a150617594b62ca6718d21f2822545d45692da61682b7411460c2f3716859bc9c5a08093b165b8b62e2a718ca716c58541049762d8400830043d921ee90b7482f343cea09750484826043f8a09410bec8790411a23b18a616c200413922f41043487ea43e12774d38c6859bce7ca0a1506179cf34184a0a790f0485c2c19160a0104ba822cc13661dcb0f15876d44a0173cd8400830042ca617d9051c8260412821e4104e8834643f4209dd04768574c15c634aaa4e6c2c2c10961eeb05f5859e4174609590be18556416f216af30fa9af942bc62a10ad66c3004139216c90564827c42de21f0906448a802b99b0c0104e48791c1a8e174705cd8316c12b60c3b0b9d8796c2d920ac90f84832248c9a1fa8afa6c2ed474296f4d8584857441a31774d860a832543e2a0c2f0b3787f643f896b4d8600827243c7a7d813dba85b24159209f10b7887904161268f4aaa6c30044a5209c8a2a6c78f41876093b05cd8256c3c8e162705138944410a622190f09875f29c9b16c9056483224e89a464d867887902f49b09c904ed8776c17360c5b069d858ec849b3da50fd45f1361512091312b45b13613c61d7ca626c7f942ba5744d8600827243e120c890fd4994343c81684d84e685832909b0b8d05669da64178616cf2b46831743cba650105c1901d4182a1e9534c68bd042de60c4f0b9982c2c10960a7930fa830142d921e2304c2830bcd8b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab30599855ac15361f0b0ed587c6ca286176f0acf877dc15ae09850acc82144b6a654d304ac85d0413020a210b109334c3c8209f10b3a830842ab61d5b05cd87e6c1a7615db1e6e5334e3b362e83042d5534ef1a60878b269c5cbc2be216c8bc69c58f414a61f533fa995d4c137a5acd0b1c9dd4afea7161d064996b3417c677538bd285ebaaea7161d05b196b3410ca172eada9c30ec2c760b9b062d834ec3bb617310f288f372baa71f5704fb825bc163e0a6504c28566410a25acd061d828ec2c760b9b0fcd8316c1a7616270f938776c140e25110b988ae0c2ca60ba304e18228c3b9e7fa30ae987f9455f97c538400858f4de26163d1e729c64c17465853049e9584ab0a71ec90b1e8294cfcc616fd067e859e41616170b0b99822cc3ae616f30b258786c189617ab2e4982c642e321f190eca87e546a0a2b410ab287bbc2aa6081d0f2285f8c3c5e73e505329af94135d719385f58206c2e6616b30b7987b2cda2617190f8c8ad04d4266a932e365ea4e10c24092ad49d8c0c2de56a9385f587fac2e660ab3059987c2c145677e2ae49c7b242c7a0a5305d185bf4d60616790419830cc3e16083d0559825742d966124a049c20042c7a6b133789c7f54106a0b3d0ff791e0c4a0147138b1e82c2cb6270d03053c5ac4e2fa25113268982fac103617330b5987b2cda2725fb10665344e174665130b919ac0aca270a532a329f98c2f8625fb04918abb43dd551138b1e85c643e321f9534099f98cd4260ba32b09c5f0c1a0609eb053c9684e1166170ab509c20042c7a0beb0ff585ccc15660b330b7987c2c14562b411815829e416061e3936a189402d02767e305f587fac2e660ab3059985bcc3e160a2b15a09df8e60567263053c59f8e10021ec90b1e8294c174616fd067e82bf42cf20b0b0b858322c2e6608b304d982ccc2de61db30439855cc18961e2b05948ad043d22156512808791412ea177118465db8e180209c90f1e8775c181e161f0b2f95e8c3d3e538318e08299416321f9504c282144b8c608610570827843c821d9b042d8796cfb020b9b062d8256c18761dbb0b3d85f1c2e4e173b049385d1c4a2266630501856f43e0617930eb18578c115e0bd93f3187d642cf2170b0f85822cc15660c4b0ff585d1417460c7104e195a0c11917e638b1e826f4b8da156b05d185ccca50566638f1e875f46a9e082305fe87f9465f972638400858f411b209fd1ebc82602b8c709c92d66830ec2c760b9b062d834ec3bb61731045187f3c15a21fa90bf2875744a397fa384e482b44152a1fa90bf282f52af471e3d05da9768c638263231e7282df410c209850acc82ab481462fd0aed1c78f416320985042882f84155a2fd104ed8576c3bb60b9b0fcd8316c3b360d3b0f23879ec2c760d07054687c34be9a08830baa9730c3af96aa38f64878f414a67b2304ce85674181e161f0b2f85f7479ca53833191821843d3e0b7d04c285664155a2fd105da9028e13b61ddb05cd8316c3c8e0d070ebe82a3411061f0cbd91d330cb2461f5704fb82c7cfa461feeb191c29ac88ca1e6abe91c2994ba47414132809348e5d020d472e668316c2e764740bc91cbf8c1479592385299a70cf4461f191a8285bcc3be6173304d982eac18d6159b2b11c25743ea608330bee5e88e3d92163d0529883342e660b0b066582eac18d61eeb05f5828f4187a0ba3062e82574138617c30419855a42dfa6b030fa98595410f208610f4d8301415660b6b056687734c786159f0efb82b5cb5063703135158f0e176a09850acc82144155a2fd106668958c2bb565c385b68791cf3870b9b0ac35670e2b0a73e4b4e1c7b2414a61e6504b28555c15ee17c90bb782ed4e586165505658272c116609b30bd5825ac12ba0a3cb961c2c64130a0be12161c2ab4c9da2fd0ae61c208c3ffa0bf8a661c58f4bf0653832e2187c649c86095d0bee9dd0ce1871733041587bac17d60ba30be182bf49e8709cd04065dd0e10020b330ab59450c9a861feb055987c2c1456302b053c90d0e3c1a160d04509b50e13820980a6a1c58f4174661430559857ac2f8616fd057e8c0ac66f21e0ca8a1d81d4100161438b1e87c2c17960a2b21c18c0aa9c87163d05d585eac10d61733045985acc1666170b0bf5877ac60560ba30b7e85f0ab8871ec9051e830f4d08617c912fd82574159608b30bd55a10ea08617333fc15c10e4fca0a52a821c58f4ab060a52a021c30f4ff0761831da657e0e1002163d0fea820d4167a080d23c1c30ac145608b30559827ac3fd64864a9c1cf39416c24182a1c1c5bf4137a0d0304819ff943b6a080caac1c2c2c3dd60beb05d185f0c106616fd0fa98b2d46055618384198294a8307080106358f3942e664682a741c27842e6176839d1282ca2ad07588305fc59a0e776a1f0ca341c79847e317a83974083232b50717cf0b4285d3a9507095d0b9982eaaa5071eeb0be158a0e58222e80a141cd73410557c838b52832942c5d6c838f1e8594c2b4616630f3182ef4f10708c30fc95620e2fca24f0b441c5ccc16662b94b841c300415921dc104645020e3e1208c8bf81c300482826b4d17408791c2e8e0b9b04ad830ec3cb62148b581c58f42dfa167933d698c0e2e660b0aa181c20042c7a0a53062e9940c1732090f3ad65940e10021ec90b1e8294ceafa0a79058585c2c3e16088b0b99822cc156616b3059982ecc2de60a8b0b2587d2c2f961f2b054d855cc3b160c4b0bd5827ac2cd60cf3044d87d4c2f461fa304318298c2e2e0a37058782fbc193e1d5f0baf834f43e7a0c933a7e9ebf4140274910b3787e94e7fa15c91b955cff63d922f4105748245417d21ee91b72830bc187a0a4904ae877b4183a08f111808767c3d0a1e450b679211412b22e810f238351c17360c5b0b3d85cec89b17afd840087b241302677d17a082fa42bd236e5061e82574183a1f8d1a415d3f610021ec90fdb8f83cb6fa098133be8bd042c2a0be90b37830f43e3a1599270e8767c17da69ad36ba59df63cba6c7d0eac85f0ab6fb1ec931be82ca410d2) (ReplayFast.packedGroup 6 0xbfb35e8827ec3f5271d10f4492dc442c616050bf8827641a3208d504e2555ae3fae6d4ab2b5c55e43df1456b8f2e8cfaaf2d70a530fa987d8c3c2a716b8ec282512a2d7092d17a6585ae112e09a525b65f9ae17c20d36af35c781c160e0b9b0b2d8589c184e4c8aa335ca1b4bfc17a6ba79593eac1a861d9f0bb787fbc3d3e15f73e35cb24c6cf15c6b8fe182f4ad8d7172d0418531ae3f723f950b22551ae8eda09810bac87ee2f0d70a090b0a829242caa084504b88f1a42f89406b8fc9857b453c617c6b7d5c34543ea54faba5d59a2aaef570bfb0bfd82e6c3f3617c70f1389a42d7570acd3b4c52eae189e0c67063b9f6ac3b1d43ab84ae87f72fb570b2d0521830748156159732d5556aeb3564f28b2d5c5a3c131e632b2cd5c55ac3ad60b6b37a585ccc11660ab30bb98572c10560c6b05b9827cc3d360a3d2255820043d9264ab0ae4879742cd22f4d0b2482a941a120a010f90876d4181964ab98bc87b2289571ec9052989894452968ab8f478213c1a6e0a77053298ba28157161f0f4f8c70444f24f28a795c5c643e327d2b063b8313c3d92168f0bc78319c2b2e30553195c763c131e4f28be95c590c10860d430ecf8779c2bee0cd722b9514ae92560b9f06a18293ad2571f2d3715524ae3f2617c705cd8766cbfc1412b84a48bd3413d20b28b715c2dd49c570bb50b865d8aeee520c00ab15d1d04e595662b85ba832328c571e3d2615877548e820d3b0b9d822ec17360c5b04ad85f1c1a8e58caa615d072c4a226ccb3d65878f4187617c739658314c2e7608bb04f185b8c18b6095b06a3975d29f97085b16549b32aaf97251125e559f2e159216c90f8483224aa996bcbb465878f29797165304298314c182616e30ae95f72eb99a286d30e5830ec127634b705cd8256c2c4e0a2712889272e10a60c130b09892b2c3974e4d06005072e2c4e0927059382e6c18b6095b061d8216c117672cabd65c2e6c1a761e4720659cb2e180209c9056485b243de20af11aca5b32e3c7a1d9b0f2d82e6c12b617c70ba39632eab160c52b465c214c18a6161336265432e8b520c00b065c2f843b1d40cb849d8256c9b155f4bbea58abcade97156b05b585ccc15660c6b04f98cbb2f6971fd7062b8f12c1876093b05cd8256c3c8e4d8abea5c580c2c795d4b85d285952da976eb3042f5352e1002163d05cc87e64120238e0bca5c27c42de22974b4a5c21ec3af67384b8a5c5a741a6d514b8b4e8569ac297169d044b5052e156216b105688234469314e4b8f4d9bc2aec970a9d044e826dacc971f1d058e826daf4970a53041987d4c1536724b8b99820acd099624b8b2982fec2c4e381906925b12e58220926a625c300413920c41052082ec42f621fb104d4856a43fae16370ec082474df157f8b8f0682bf417456f8bad458325ce31615990464830ec1476093b05cd87e6c12b61e4705dd827ec8b16568b062b9362e3c7a34b72ac5c5b8c13c65d74a2c5c765c7a8216a5062b9262e2bc61ec4b8c5c566411920a3b0fcd827ec3b2e16a5062b85794c215568b84529aa2acd1708510acc9bdb2f51709030b0656a2e134a1d96b545d15342cad4a8b84b682ed43dad528b8ac38761c17361f9b0b1387f1c991725113a45c214c18a61ee329855122e3d920969052682572d1171ec91b728a792e1170a3d061e85974cf6a2f94bf85cae54be17349306595bc2e14a64f0b93f2830f2ee170beb040d8b3b42e667b0b8b59859743cd628b4a585c2e6c3df5730b92028294aa6171e3d36b88c78a8617163d052982e8c45da790b04918240c3ea64dad35825e42e2c7a0a5304de933742ad608331eb65842e2bc616c4a085c7dd419a22980af05c2bdc13ee17f706079282c6cf20b6b05599f7cc13e63504a505c58f414a6358f1a8285bcc13e61df30b9982acc13660beb05b58566cf0170ba32c05c570c6809680b8400858f417d61feb0b9982acc1666156b0f85828aca2860a793549826f43c720b0304c087cd44a0173f3a74c82602a7e70ba31b0b8253287e70b5d06745f7ce6cf2156b0b99831ac657575f38b6882ac2abe708010f648e58c7fae0c313b4085c4454f171f385c683474bce60b8306a18590c108642f30acc953caade70d3b0b9d822ec17360c5b04ad85f1c1a8e0b2724b958bcec2e65172a179c78f42cfa1fd70f7782c7c2cbe6eb2aa79d43cc180209c9062082ec42f620a653dba82322a1e773733fb98299493517f738b1e82bdc13ee0c0f04de855ac16d647738b9982acc19960c6b0f4d920cae6e7163d0b8c87c648ae66573057b827dc181e09bd102a8d412cae75a7328b9515ce2c7a1fef15a088154137949738f1e82994eee9517385329ad32c2e70c0105329f604ee515e73b5519db8cba660bb52259951cc3eae09f720d9569ce14ca4140b539c5c0c19060b04b939c7a0c3af952738bf285bc4e8e54273852987d4c2f860a9b0b9987baae8e71d5d0674551ce180209c93dd983104176217b10feb82f84c0e5507397409edd2c0e70a650664830ec3c760b9b0b2d8791c160e0aad23d9cba0415197bb3906685ccc16160beb05d18270c9366086120d9830043c7a0c590b2c826142b3208513cd9cbf4413f237cd0aed526ce2c7a47130b3c986ce2dfa7e62a0d9c2f84130a159921615bace3c7a1653066182b0c2d861ec30ede8f732b5671ec9040d8e2742d661ecb0f359cf4c2ca97cb38f6485b2c3f56166b0b2a820f42ad2095ca259c7b242c7a0a530f32855942aae0af704b785f24e58625fb066582b2ca8ca17330459855ace6120cfd04c28566410a269ad0f17857c410ca6f6cae99c7b242c7a1e3d05299ea4cf8a65d5329e982e8ca0660b6128a182ccc196617330559825cc10960ccb0f7587a6c7e9a1e650ab28555c15ee1eef0be4897ec16e217c3058c82994b99a0b7d067e96b343afa09450b09878bc2bc634aaa419c294ccfa61f52a819c5dbc2b3e1df7056b85664130a08512da982994b59967d38f648294c186608330b2a8d274e7a71569041e54f4e10020c0105f587fac2e66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16af0b37859c42dca094504258312c2e6608b30599875cc2c961f730b8582b2ce922546b0b2a5fb1eb98e4006af63d3b1c3c3a66c6a763c767c2bee6f470ec759b1eee8e7cc70fc787a3c5fc60a770ac78765c14ce454727835f31ede8e5cc78400858f417320859063287e943aee17770b72944a410960c4b0b99822cc159616550f0a8ed32de8f5f0b122a9001aee8f163d052985af43f460863053185c5c146e0b0f05f78327c3abe0c650fd28313c2d5e166f2bf88317c8a8f533b05da82ab47aaa0b911e205c51e180209c90b1e8294cc9f60aa534c385af42f461fa304318298c2e2e0a37058782fbc193e1d5f0baf8767c3c3a7d813ffd919ace676533b062f93424b05209c305e187ea4770a16cf04c28313cafe216af0af185794870e1e41067a9561c111a0919043a94c2c3f2617c716488209a870f0c750bf882b643b220c211a0882fe2ab0f1689067a901ac111a087529855a61e123a16532c83831dcad0e1ed304e99dbac171a2fe314e58e7aaad0f158f39439aa1c133e1f6f3b835aa1e3f1e1e8f345d5ca1e3d1e1f8f324385c3c3bee7ffb299d85fdc6b1e2fe31ee55921e810e0b9f2ffd8bf8c184e165b058394cecc10f32bb052f5021e5fc61d8f2f3594cec9e0f32bb05c75dc1ed1761d8eab83c781c1a0e0b9b062d834ec3bb61fa91dc29d7caa60f58073183d4cec155a1e07068382e6c18b60d3b0eed8ee142d620b911eaa5641e1002163d340387664173217990fd387a5c19ee1ef704078583c1a1e15f7360382184880e166b055987c2c10f25e6b299d82fdcb80f1da326945b01e3f721f0b0559859ac8cd64407af3594cecb00f32bb05fb5a01eb3365f0b122a8f394aff5600785c68caea800f1723372d5ffeec7f61652affdc78f42ca616630f3187e4aaff779fb0f2e9cfec10797bfb9b3c82dac15661e9b18c15cfee14a653fb84199b96ac7f71e07058382e6c2cb6162706138944410a60c5306098ba8af3f720cd0b9982c2c19960beb237d8d9e416d60ab30f4d95bec3d2a31833e5955bee2caa1e15372d51bee2c7a2735238988f2cc3660ba2b97dc20043fd60ab30f85829e447961639051c971b411b20980b27dc27242ca6091d225d952ec997609a52f8589154b976407b2c5d85d943eca0ae70eab85bdc16de15af04899a9ecbfc2697b0f039c5ec17361773067982fec2e6616b30492855ac111617d91b3c829e2d2f7533b3184833bae2f71e07058382e6c2cb60bfb0613834943f2608090af1829242ce2092ebd3dc206ce8ba2d10b53dc766c2f360b9b0fcd85f1c2ff61f9306928758c2bc608090497859c42dca0a490bb987dcc2e6608b305c58312ce2d5407b84e4878f42ca60b9d0bce87e7410ba161705eb8283c1a3e1e5f05af87aa419a60c6f0489986ecbfc21d9b0bcd8796c17361f9b04ad85f1c108e17470fc982bb43dc621e2b0dddfaec171a6308bf5dc568c3f3e0aad299d82ed43c0e090705cd87e6c1a760a870ec38571c2e9a0b4d19298a7b42c455cbb84cf87dbcb1754cbb8fc787a3cb17554bb867b8203cb17544bb85f78757cb17717233a9d5a2ee149e084f285d5c2ee2b865f4aa85dc29dc2b1e1d970533919aabe770b8f053b8563cbcd6533aab9dc300413920bb1043892a2ab6775ab3060a9d174b565733b8656998aaa6770aad13fa58cee155a0bb5042882a34788225950f035d4ee1392165305899756ca0761717051b82c3c193e175f0ecf859bc50da5fe104898c14cbcd65b1b2ae885f1c104e0b9b062d834ec11f60bfb0b138281c3f523b85128892dc43d12635b069282774170a15d305f282f543d0a316ea81dd3f6c2c1e695b04d28213abfb70d3b05fd9e5929fb70c010f1e9b5c4bbb61d99052c8796410ce09970fbb8244cd3360b770f529a56abbb755db3ced87e9c8bb60a66aaedc7bdc2b1e45db84d29a56af3b7286d2f359076cd2b609a50f528765cc4b541db840087b241392163d05298594c17321f990f4b85ddc2bee09132ff096c6caba217c7041382e6c18b60d3b047d82fec2c4e0a070fd48ee144a221e8925b883494170a635b046e827742ba60be50fa982f54153609850b99859dc2b160c6b0f7285de412d2083cb1add506cd7a216053d755756e13921e3d0b298598c3cc615630f8b858dce3d61e6eb4add866c8736615b20ad8765ac2b7625b20add7c2c48aa6e5aaf2dc2ab49c556e5b852987d4c15361e9b0b9982acc17d60b6b1b3c91c4c17466b03266e5896e13920c8f05478213c14ce15e30489957443f262f6d0be38209c17360c5b069d82fec2c4e0aa7050387ea44a224b712dcd82f9417aa479b8f428228c111d5b9b8f1e8594c2ba609dd0f1985a0cb9d5439b8600878f414b21e5904338265c3c1e0b770fbb8244cd335599b93f189892d33755d10af1824944a7e1f92b0cdc30043c7a1f850b3885b94f936629b052c8796410ce09970f0787ddc122655d13bd582492c5374c9b3df58763af9370a5313129b26e55da0c6aa64dc2724135a7beb05478213c3b2e0a670ac78244cd2366d712f3597f84aba25b1b0be382e6c1a7608fb05fd87ea4170a336cad8dc27243c7a1f93042987b8c4a221d7d19458789c11ea1fa90fcd822343d1208470636827b2b23732bb0ff35a46e13921d9b0bcd8216c14b60b9b0fcd8316c2cb617c70bfd85cec2df608530fd482e1416aa336ca50dc78f43dc6530b0ebe823d4a702088d04ad831b4148e0aecaa0dc27243c7a091338e89af44173617c70fc98214c3dc625111945875f43c4e1fa9047a87e6c3d1208470af65efae14a61f53054d87a6c2e660ab305858212c19960a1b065985e2c2caa24550ec2931acf3d709450fac87d8ad3d716e504a2527ae9dd609c4b8f5c7e4c2f8e0b9b069d82fec3f521f1519b653bae2fe21e40bb75c78f414fa167d048b955aaf5d709c9069d87aec1a321fa8b975c27241a760bfb0fd487c542e495ceb84e4878f43b1e084f0ecb87e3c14ce158f064782a3cfb02346304898578c3afa55d10fc985f1c3f8e0b9b0fcd834ec3d76) (ReplayFast.packedGroup 6 0x3b85128885e4c2bc616af28d6825142d9e0ce5311c55c3ea61e1fb7122a87d8419660ab304f997bdc5e81530f8f64827243b120a6526918767ca2860bed0f3082ccc3e660cb30b99822cc156615990ac582eac18d61eeb05f582dcc3c9609f30f4596b34932e0ba30f048bd041876093b043482e6c12b60d3b047d82fec2c4e0a270fd489444ee9a1f0932b39efdc2cde083d041283094891615690f2e8285413722e790be155fde8e825cccb3fbc2ab4176a47b2bdfbc237452de7aeab5fbc317412ba23010b6785f94b76943f7a2fb937dc3e3a47370fdb537de8e6e1fb71f079ecdceeed45f78f64905dcddee1fb7122a87d8419660ab304f982ca4bdef08692c4b5bbde3b123e0f054e87b24feee0c6b053585ccc11660b330b798312ca2860b290ecf856645d021e4706a385d1c17360c5b04ad830ec2e761e5b0b649cb2c18e269eb0b575fdde147a0c3d062e9eddceeef51430ecf856648eef5ccd17405edde3d920b3306599aa5c2e660ab304258572c105609f30594855a42cd21e5d30fa8251418be74970b578578cb92e2e8105da9970a82ef1ec90f9282e54134a16a50652876e43f6e166f054e9c1dc16660cb30b9982acc2b160c6b0f7582fac13e61e8b051e82e8c165209690f2e85f0c2ef208a30f3c5c1dea2861d9f0acc8ba043c8e20b905cd822246fe177b7abeb976dc3e4a09a50b5287edcc76e16aea5dbd1d043f521709046458ede3e3a6b9727e59d8aabb6f77370fdb9fcdcbd6e3e0f0f8e82c4c9c3a1d9f264b82acc196651b78f85828ac836f16793c5b829e2bd6f58b704498f83c3e3a4ab70b99820ac18d60c3d34269b872956f1ec9059985bcc16527437055987c2c14561679053c9e2dc3b3e5a7331cb5e2de86860800ac5bc7b2416361f1b0b9982acc2de6743705945fcde10c23e0f054e85664d69977378ec49a4dc966e4737922a9ecde1666173306358f7b2966f45370b9982cccd92e43378400823cc3e16154904a4859e414f216c13bbc514de3d92177306358e292d26f4037351b8bd042de65a570b9985dcc16160b4b066582facf15a15490b3c85954460242f8b51bc2004e86e0ab30659823cc3e16154904a4829e414e27778ba1bc7b242d96166b0ff5828f4174615690f118270c2caa0c152181500de3d9224550fb0832cc156609f32bab55f5e10021ded316b87c947c1e0c650fd282994183a16af0b379075cf4ae2f410b7987bcc13e61733045982acc16161e4b06599d2444796175904c05075e2c2a0a0925d08592c3c961733045985dcc16160ccb0f998595448aa23cb052282922c5af1ec932cb9ae5cdaae65010fdb8307448aa17890ecf82ccc3e660cb30b99822cc15660c6b0f25827cc3c4608a3061799d5caeaf7a57059459d5e15d24e2d056e93112b6af09c90434879743f52083d0f848325415a208dd068c5b55e16267b970ec4830743b3e7d812f359cceca6760c5f268482f0c138616cf04c29895cf4ae2f412d2b97414770a09992c145e95e10d24126ad2bc5bcc2e660b0b0b3c95b7414f162578f648272415d215c9056e96814182a1615048a859bc185e1e230489990c49b4272a105cd8209c1a761627062d87ea4770a25110503823a417a97b978fdb85664f9596b9784d285a943f6e462b0b5758e5e3f6e1d893e5695bcc8e816d9786298214c182638ad19455965ec5d21fb7060e8767cfb025fe0a4cbc5a94194a5be50b575865e13920ae90fd485bc4119208090544859bc2c2a0ca527168da84f1596a978f6482ccc196617330559831ac13e67682ae4bd3d0c3b3d6c9785599325e2cd63decba4bc20043e821db4b24bdf5b418014497844a8574af12f229104005625e180209c90b1e8294c824e0b8321f385af42f461fa304318318c14c61717051b82c3c17de0c9f0eaf85d7c1a7a1f3d0ecf878742e861f4317408313c3c8e094706a382d1c2e8e09a505cd87e6c18b6165b04ad876ec3df608070f0385f1c11b61fbb0bfd85cec124e16fb0f2d87ea4770a25112ff09959c2f0a166f23f38317cafe216af06328578c793e0be50b6282b142fe21e410eec87d442d120cf504c287e8417aa0c95055c51f9e155a0bb50f8693c9c16ea0ad50f42954b4bbc943e7a2b3857dcebcd5de7864a85a543d46162cbaf3c763c134a6f46b2f3c78f42ca615a305fe82b8c11860c83044192dc42ff61ffb0fcd8256c3c4e0a470ae9827742bd946e78f1e8594c2b460d3b059d85cec11760b9b0fcd8316c12b60ac70be385fec15f60b27128885e4c2bc60bfd057182e14118615d306418225412495f678f1e8568c3baa1d551dc2834ec1676173b05cd87e6c18b60ac70be385fec15f617930af182ff4170a08c3064182492cacf1fa534935159e1002163d20b382e642f32292b28b3c31dc134a0878a0b3c247413921e3d203387c94134a0aa50fc78299c3b2e17430fa182a3c3d1e0a4f0427829dc2b1e1d7d0f238251c1a8e0b4705cd87e6c18b6165b26935a19e6b1e0b8ea433c276c470a0b9b0b838763280cf0c0104e4878f42ca615a30ba187d0cde8e1e8f05278213c14ee158f0ecb8299c3f1e1d7d0f238351c2e8e0b9b062d8256c13b61e0706438271c2e761f070f2d87ea4770a5fe1295382ab4176a62a70f8682dd419ea1d8d0f2082e44430a174d0ee98588aa54f3e2b05c758a9e180209850b5882ac43b221f510f205d29e2df2228506728795413867a7b05d15a29e7bc25fe0a453c2ab43e1a1e07068382e6c18b60d3b0eed8dbb29e4f0c010f238351c2e8e0b9b062d8256c13b61e070b9d8796c3e1a3b85067a85ac417221e40a693c5f1c2ff6173b049385bec3f5225113493c7c543d124aacb893cd63c2fed5127afed82722c24f570704e45049ee28e1f25056a85b543daa5ec70430831943f4a091d23e38763c189e0a4f0427829dc2b1e1d97053397f842bc21d9b0f2d82e6c12b617db0f038561c2f8e17470ff88bf8cbf8e5e5b278357f1e3c7a08f50686875f43dc667c7943c8764a8f8f08010b1e8294cfd8e16bd0fd18218c14c6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25fb066585b2c2e660ab3059990cdad2ff7def04d285a942f6e1da70f9b8578ccf7e0c6b0b358f3944c8a1733055985a94194a0b370ab582a6c3e161f37045b8579412261e233bdf826dcfcbe575f0be387f1c17e20b9b0fcd8791c13f62e8104e2825642db20c790bec8d1eaef7f163d2df79ca7acf7f0a3d061e8317411ba73fb29df9e92c136d53bf8600827242d4a0ca50f9b822dc12267e5f0be387f1c184e0b9b0fcd8596c3b360d3b0fc38791c3b0e0b0717409aafc16da0bf10bf887ea4a24e1e4105509561ad57f0c010f1e821d418ea1d7d0f2087bd473755cbf8edb8c704134a3ce4ba5fc7b242f921fc904349f7bc3e4a09a50b52832949896091d3e8f9397c116e1f37049b85edc156e08770f5b82edc3b4e533eb59fc791c2c4e2e81154854cfe180209c90f1e8244c2bc6575f216f910fcf47e0b9b069d87aec2f7616070fc39449c9dbe1fa90ac087c543d12615f0af6834642b0609f50ee885ae2f47f09c90f7d85f1c2f261f9305aa833542baa46e7138e827143f52095925b885f6418f1443f8600827243c7a17f1276f82e6c2cf617c70bc987e4c16aa0cd50aea834cc4a2246e7138e8f27c3c4e0927069387ea43f360c5b0b2d87a2496e209bb042d829ec1a4a0c830f20823143afa0b3904d0877f42af20d190f7c82374166e2f65061e53b7e180209c90ecd834ec3d7651270f2087ea42d1209a10f8a9857c1a3142df8600827243baa08d50bc985f1c3f8e0b9b0fcd8766c1a761f872893827ec3f5217d90f4487fa418f215ed04ac85e8493d5575f860082724fcbe17c70fe382e6c3f361d9b069d87e1c3c8e512704fd87ea45d0217d90f8a87a2418f2095930af857b4c6b60cf5046a927aac2bf08dd17f1830f2fcbf17930fc9834cccb514e5f84e48594cd8be0b9d0bce87e7418de0caf048982a243dda15e30af887e1cf386156cb62fc78f42ca66d9f0f3e825f42cc61e6304b18558c2da61f170f57879bce73e6f9ebfcfc28ec3f361d86b7cfd0e7c15120b9f2bcfc57c411920c3b175c82e6c19ea1f8704f65ce7e3baa47411db685e4a873f669f0b1e5f67ee1024d2323155b67e13921653250f93a7c16ca17650fb29667e2b5e699f84978578c2be216c50f7d82e6c17f65e9f848982a241a494e9f8b1e98a7cb43e669fa94f831acb7de17330ab582a6ce53f730b04de54a7ef4960c3cb14fc78f414fa09170ede87ef414de749f85578578c2be2449f84e48568c12260a8920d68232418761e3b049d82e6c2cb6095b069d823ec17f672eb0f638289c3f5217d90fc99959c18f208c3066a990d2fa3f0b0b0f8585ccc15660a9b0b359bc2aca3f41410af8918ac5d021e4706a382e6c18b60c3b0b9d91d042d915e1fae9185cbc8c3e17aebb0fc579c175e0b2f230fc2a24835a6be4ad0fddfbcdfde67eea50fc300413921e3d062c8796410ce16f70fbb82ddc2bc615f10f6287bec13f6581f85cd87e6c1a760a3b25db5407e103616b30f358baf2ffdf1ed32ff7c274cedd56fef85d78cbfc165d77ef8bb38cbfc3acd67efae9185cbc65fe17aeadf7c58f42cd61e6b055985acc1456081b3fc55f7be14a63ce529fd830f29bdf163d052982af42d7a17a30fd18218c18c60a630ea982d4c2e2e0837051b82c3c17de0c9f0eaf85d7c1a7a1f3d0f298313cef6e644f2c77877b4d9de4cef0f8e9a8dc3f6d6cefba77933be134a78eeba77d13bc3e3a7b6f0fdb513be966e78ef8f8e87edab1df452f307787c9414ca776f1f07583be855e712f37b75fdbe5d020be115505bdbefcde1fb73bb7dedbc10d26a37060e9625af6df08010f6482ca42de609f32d2b85ccc156678ad0bb982c2c16960ccb05f5832cc46021679053c859544cfe09e504c0829142e420a48bf37c76242b321ec93e5693ebc165216f30b998212c17d608a33b15830bc3b36085b052d87a1417360c5b0b2d87bec100e09270b7d927344a220b8d1180901d42d9e0c150f4a82f54c3ea17e5360e53ebe10d257aebbd7c244c8dcd57af84e49d8acd83a1d9b0bcd8216c14b615f105cd87e6c18b6165b0b5785f1c2ff6173b049385bec2dca1fa91288987d4cace084b06258292c2cde1733045982acc16661d730b798592c3e96170b053587fcce7ca1679053c9b53cce3942af84e48569419260b1b0f8d8226cb16e1733055985acc143a081d0b798592c2cd6088b0fdb8767c5e820a7904348788c114617d9061787a142b320be12d66830ec2c760b9b062d834ec3d761ddb0fd496d5c5bda774d34a5514be15d2442f0589950bcac5e712f84d283294e89e1fb6a097dd8ac15c21d9b2aa682e6c187608c8ab17d2cdc3f6e4c970559832cca36e1d9f17408351c2e8e0c5b04ad85cec3cb6474113929f2b2a85f1f25259b8f83a885f09c93ca787edc134a0c1d0ecf8ba042e861f430f238251c1a8e0b470ba382e6c3f360c5b0b2d8256c2ab609db0edd859ec100e17c70fdd85fec2e760c7b049385bec3cb61fa912889873c18ca1fa50b579075c2cdd61cfaff08ee14a59e5f4f0b2585ccc19960beb3c56859541746230106728270cc47216cea967c300413920c150b0a824542cde0c2f048992ab43d0a179304c482f542bc61e410fb485da42fca0c750aec83082be9f165325d0859bc122617930af182b8c170a15d3044a83494124a09890bec85ae457a21e851bf15b53e182a1e953a2e82e8c3c4609c321815e53e3b1209c9058982994d89e624f0acc9d8ac3b36085b05cd8316c1876173b30cb87ea4171a16f1203a823242c2a0a890b375893e194a49970b3782d2483596c4fbdcb83294e89f499722d6859bac89f1ec904e48218487ee1ded2b8782ba42b92798f0fdb8f83c9a461d9f28a182fb416661f330b99822cc2b320bab063582fac3c965acd24cb830ec17360d3b0fd485bc4d7ee4d7505f4820f2f31f09c904d2891543ec217890fc482ccc3e661d9f0b99822cc5d02084b05f58792c3c8e0d470ba382e8c9c5a0b9b062d8256c1386166f04ed859ec100e17c70b9d831ec124e1e5b0fd28244c3f52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb70af1857c5558215872c0f8761b3b434a1f049b7b687a94208770bdb8769c166e1f370af1857941226c5a0d2d0c308d8181c5a1d7a0a5d05d3421dd50bc9896542f8de9a18600827243c7aa2a14d5082e6c3df617c70bc987e4c16aa15d50699894448dce271d1e4f8249c3f524b71062d8320c10b61d7d0b6c877f4138a1ef90bf8855e416721e40cd50c27241a7616270fd4894443e2a179304138316c140eb4a0d150c27257e8217c7041382e6c18b60d3b0b138281c3f5225110f8aad286130a0bd4ea50c78f42ca6c0a10b318798c2ac61f1705de821f43d5e1ecf39cf857942be216c56490827ec17361f9b051da78838143ef214f90bfc862bc60ae30557bcf033e4315e30eb37bc87368209135d908593c155e34ab39cfa788547820b9b696085f1df64315d50bc96ec8613921e3d0b29a448415861ec30ede87ef4159e739f0af88579592420b9b069da78843f520a3b049d87c542e121f9b04ad9cbac13f60a270bec827142f260959056c8575418f29bc10585820bd524317331736724862b460c3b056385f1d60427882c890dce7c69569e2105cd85f1c2f260cd50544b00833c430c0104e48766c1a760bfb324b87ea43e2a17090b929c20db781c6218600827243c7a165305ce87e742c2e0bd705078347c3cbe0b5f05db832bc18de0ccf0af1857942be2156d0ac38761c2f0e0b9b0fcd8256c3b360bfb0f2387f1c3bf609c50b6c82b643afa1e410f098222411724bfed410c2d942eca1f652ccf82adb604309c9046485b242e123201139270086180234ab39cf82b24e10687c105cd85f1c2f260b550aea894444e3a09270b928316c15426a74c3e0c30043b3651276de0c2a843c819bc186008766c3af61e41059c87813e78383c151e091d042e7662832b7968f06cae63f394d6060f06139209130544906b5b3821fa90f8a9c6352b82f5c185cd823ec170a624acae0c30ec158e17c738419979d33820cd50429767068dce56f2cce0c3004cbce1f15348d8214c3c8215d505509d253238309c90f27858bc2bca15f14b6082e6c18761efb0b6285e1415f60c5b0b9d87ea48e824082cb60c27241a7608fb0fd491d042f0a1f0939ac85b1335835a7319499fc0b55830c010f1e824d4165e15f10eb674b06139234ab39cfb13042f8e082705cd8316c1a7608fb05fd8589c140e1fa9128887c542e120bd50692857941709c4c184e487e4c2f2646e705aa833544a221fa9138e8249c2e120c5b04648349415f615f105c2703062ca62511197e8574b7e8317930fc989444d8962e80d7a0c21ec14f60b9b0b2d85f1c1a4e3f2acba0c59ec3cf60b9b0fcd9fdb30e83163d0be1826f479c21eeacda0c27243b52b340d5a0c27242ca61f6505b7a4d03668309170f8b9dfbb2683092f0ad78578c12260a890af8856645d7208c8cea0c78f43f7a749ed6a0c5d1c74c2095b0f2d9d8ab6a833ce56ca075506180209c905d887b5c2f2e0ad7053282614cd15d94184d68924c15661f0b05b5859e414f2ee4105d182fac2e660a9b7f209c10c1079fe418f64877742ad21e5d2d9d7b9065c4a163cd720c58f414a60b0b2389859e42dfa86410619820cceada6512c320c7d4c14a5fa418400858f4173217990ffb8a4ac18f1ca418ae497bdb14830a5317ca820f412ba1f530fb188c0418660d4534ea7f106602a1f52de20cbe54f965dc418400858f528820b990bcc823dc3fee7d1f063c7510614a25272ca20dd2fd70821f250532972fd30827deedc20f5804123a8840cc20c294c2aa60cb704d29e3fb1083cc81602087a74181e16ef048f8557d9401c041f7c08599415ee156f0577877bcadfdef8184e4878f42ca67def0b52832951b02179d0fce8283c1a3e1e5f05af832bc18de0913054487bb43f0e0847052382e6c3f36095b061d85f1c128e1ffb1992877543aaa179335e585c9413c642acc6c0c30043c7a15a35f408590414b21e590b7b8783c2e1e17bd063e82ddc3eeee881048982a24164a0bfb0bfd82e6c3f360ac70be38789dfd0308c32be56fa06139216536d40a98042eca1f650497856bcbd3e0913054482fec17360c3b0be38cc943baa23baed40c78f42ca61e7d0b318798c2da61f17043e87abc3cdee88139cf82a24664afc818f1d824ec2cb6095b0f638289cd905cc81ae5fae2050902a4815300877bd31020876d240c2bdd31020936c240c599531020ab6dc40c2bbc176e988184d29f7bbd10309c90b29a3c043d3a179d0fce8585c141e0aef0f2f82d7cfbde0ca506378244c15121eed0fc3af804108d8f018f1e8594da602097d0b318798c12c615630b6987c5c3bde155f39cf9f7bc2d4a0ca50f57879bc1512579ee980c30043c7af901052c8796410ce0af70b7b8303c3c1e7def0b528329416ee1f77048982a24164a17fb0fcd82cec8e826be4fc80c27242ca6ca010b3285d943eca0ae70b77827bcfbde0ca50ad78244c15125e9f05fd85fed7c030b9b0fcd830ec2f8e179b04a389c945d023a6d0564758062aae1dd726259f7bb4c03ca010ab78247c2e3e7def04d285a94194a761f0f5b72806fafe9401050b8597c63820c6b0b358f3942e660ab30b52832942ad61f0b0515822bc10de46ff0f4f87834dbfe160cca00d5bfcfbde16a50652967fca7fe98013bf79748b30031e3d048b876f43f7a0a6f05578578c2be2091305449127ce73e1de50464910d41876093b04ac82e6c12b60c7905fd8289c2fb24bff8bc982d542e4953ff858587c2c2e660ab30b358a2d2dbff08010b1e89c84120608a104de827f418f159ff8529907fc16d66f4b0559820cc6fc941ffaf7f8567cedfd5effa94f831ac9b5a77bebb7fc2f9cbc3d56ff867387bbcdefd46ffb67f89c948c562e810f238351c17360c5b061d85cec8e826496b67fc796c72724fcaba7fc566417c231390ba1918aaf1ff163d12fd8332c2d9617330559855accf5a1f0b2d89826f2deff5d230bb792dfc4bf60ccb0b6585ccc15660b3328db52dfe2d4a0ca50f179187c135d437f8f5585eb2faff5cbf34bf832dc134a) (ReplayFast.packedGroup 6 0x9853d2685ac3e0630c010f1e828d42c6a87d105a7680c62f6e08770f5b8769c2b6e1f37059badf44155a098553e863f4613120b390b926df46136ed7d185f68b2732fa30bf1123c79f46bece2f6cd3e8ee5458fa36cff2ff061f4787a20a1efde8c5c7c153e761eede8c217cd7c99bd18b1d9925bd7a31ec91e72ab14561220b2930039b96c2dba083d04d6bb74387a3098505f09229bfba31fed76e8820f42dba6e5af6e8c58f43bba6e5b1c4e834541746c451328985bf42cf1a5d18491971b38ba30a65384061746fff6088cfce8c78f4b99a2e8114369872c18761e3b049d8d2dc1736165b04ad8589c160e0a2712888223410a60c0318f167b4618e20ce8f768c7b641841aed18600878f43b361e470b13879043afa25110ef887b643dc60c210ead85d6c3f36165b0fe382e1ccf8d8ad18600b4145d1a2c4d1067abd3442f2216b104ed8776c17360c5b0ecd8791c1a0e1e4117408f1e3e9a309c961a887ea418ea0d3b05cdbf54389a38b510468bcd442d6217910ec8b0d43d1a31e3d05f085b842bc25fe161a88766c2f36085b0f2d85e442fca0b9b0fcd8316c12b61e0704e385f1c2e4e083b04238249c2e8e25111740919ac18ca1fa50ac4a894443660ae305ae971ac3af98b518558bcd4613b61ddb05cd8316c3c8e0d073d4170d4618022a0104e47f546180209c904ed8781c2d621f0d0bc88764419ea2a00daa8c30043b361f870f208322413d9c5518556ae5430aa309c947c89ad3372a3915117e88ee141a76173b05cd8316c3c0e085b06a3b794322a309db0eed82e6c18b61d9b0f238341dbca32e8115f16794618ea1df1044682db412da0ae30bb69286baca31679053c87d642eb23c68e328c2144c6760aad74288ba04770a1e47108885ac394a30bb50556875742e9a0cb10b86830b43b19a2518f1e8568cb8521ee30ebe921b443660aad05116b14614a694611da2859e42e660b5905f591c4c4602af90e228c2c2c3e1617330559af103b0a34f27174098c1bd0a30d3b0b9d82e6c18b61e0706a399fdba0a316d504ea8ee141332173b062d8216c1a8e5fe1174098c1cb051af91a66e830ccbb598f9197409fdbc1a8e16f1172f65e462c5e0b590eac8f1a38f230c010f1e8590418b20a590b2c8796410ce09970b7b8783c2e1e17810bde831f525221f25056a85b542eaa3ce55ac8879dc4e6aac91049b8219416edb5918f64827243af2b091059482ba5a52209370fd287ddc141216157b488292418e2de910fd4834ec1736167b0f7c8270c17460beb38ba9cbebbd23dd110bc8855ec2cb616bb5e88833a3ed2317730fb9823cc19e61733045982acc2d660b330ab58782c2e9616cb0445859542cf2267f13e58f303a5231d894e4864a472a220b770b528f39519221d895648879dd392309ad38f99782b592315594a30859e319231ec9049b89cd43cee0985584882ca415d2b89174488ee13712309c97f8887ea5d1230d3b05cd859ece94e085177086c2462de61df30b99826cc17d6159b572082e8bfe2309c90b2985ca42fca17916e88859ec3cf6157b05cd87e6c2cb61fdb05fd87e1c2c4e0c070b5d8329c4a229d1105ea856257a220ce9418882b8c14da15d30609858cc3dd983118b29af8452e81bd118eaebb843ba2309855708674462ca60913049285554112a15d30571a5d055c2195118b2987e159c22093704d289cd479ca1e770af185794158a1efb04fd857ec17361f9b062d8589c3f8e08a7128885e4d7c230c130ae9a9685dc2332bb0bfb6b8462f2216f8e708c76242b469a110af88578c3d8a1efb04fd82e6c3f3616270b6387f1dfd019a11fa0887c2514221d49760862846139215f16e0882e6c1a761fa90ef28331413f61f9b051da7043b8230c3b4e08c2f842d91ec11846a91d04198a4b0b069d7d0462b32a4110ef282bc4e6b20cc4d208fe0442be215e31a9f7e0463d9209c90ef18244c3eee0ca557f082e6c1a761fa9057482ca4dcb61ef304f98785411660ab305b98792c2f1659c2d7f0c30ec17c20ac8c7f0c21a56a821f250ad2826942d4a0ca504d6b77830fc30d3b0b9d822ec17360c5b04ad85f1c1a8e0b27174095f2b67c347773e2674f863aaa4741059d85cec3f360c5b0bfd82beced19dde184e48594d90c294614cb0b2784173a1f9d0b0b82f5c141e0d1f05db832bc2bc615f10acc855b42b0e8ae10ec372787e3c209974ed07c7861392fee104d487f5c2c6e0c570b2b8cbfc192dfee1fb70abb8552c217ef4770824bb5dc308770f9ba3b862bc6d6e0fb70c2dbd52c21eb6eb70c27242ca6e2e105b287d9415ce0ab70497857c42b3216c50f7d827ed15c30b9b0fcd8766c147692e1bb1585b23c5c3a9610bdb8769c3e6e08b75e70eed842fe20801060082724122642df0b0e857d53ec20b9b0be385e4c3f260b55066a857544a2277af138e8249c3f524b71062d85f6410b60c790f208756414420b3904c085cdc4c2a0b32cfb0c200418021d9b2893879042fb20a21059c831e42e6e1d591c42a1d861302717505f56ed86180209c90f1e8594c122642df0b0e857d4f47e0b9b069d8581c3f0e162705539449c3f5225110bec87c543d121793063c87f1c12b21f9b04fd8271417ca15d304ee878ccf5d6f4610af6665861356a4610ed56a58613921e3d0b29a59843cfa16630f318558c3e2e0bbd043e87abc3cde739f0af8b248417360d3b05fd87ea43e2a1709069265987b0c2c6610b8f9d87b8cc39b4104e4bb18414de162f0af885665c4c20b9b061d82324b59a1f0919009d8abc4c316530ecd8589d2d82762b286582f9470a634aaf630c78f518c21dbd4ea06318612269120fa30c560c2f420a2d04fa6518616161f0b5230c5ccc1566156b054d87fac6409d861cf908578cf9060b2f7f90721878c42ffa14ed0b1e84116e15af0f3785d9c2c5e15e348e07fe86180209c905d885ec43f620c57064b85e5c2bca15e30b62827ec3f360a3b127f71e86139216534ed0b2e8416ca17650fb29a67c156dcba18600827243c7aeda1051a8579c165e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3d05328944492e608c933318220c3e0609ed053685e4b70931f250464857c4191e08a50547894443e2a4aacd824c2e0cf4d5d049bca585b2320930c0104e4878f57e129b0950c4b2e24146a1635049a8287c111a0aad0f038341c17360c5b069d87e1c3bb63b850b5882ac43f22bb090fd47ae2613e654dd1b3c72e26c60e17e7062f8307c17ee0b8f047785b5c2f3e0c850496b3625db12b9890adb7b6262b326572d6c4c7c25b7e1cd89858c82264cae615b6dac4c7c2586a1d589db849042c3c0e0d07309382e6c18b6cff0dcc4e2c242e6691890559827cc3d36e1f1052987d4d4c12349cc8c4c32cc16d6b308d0c4c300413921e3d0b2982904176217b1043887a5c2aae1f570eeb828dc170216a90ecb87b5c190a0aad05da94cec3c0e0907068382c1c17361f9b062d8596c3db617bb0f2387d1c2c4e0aa70ec38776c3c76573b0eb6831742aba15d37f8485b543daa095505588bf443e921797064b822643dc609930fd2875f5c1120bd1049682a8c4c8a25bd0f19782264fa20ca30bba832e43b05ff098f718938b7e130c0104e4828442c221fe7055694cec430208b0db84c30043c7a0a8d0646831d410ea17750fba8cf8376131e19040c85bb336131e3d0f3e858dcc60e0a5ec584c2ccc2ad6b3099b3cb9423a6130c0104e4828443c221fe7055682ed4614a3d950ba66742615aa6306f684cd0ad9211ad09860eb98239a137fef0b29634265d02174704ad8796cbfc2a508f284c9155a5e1a5098ecb8299c3d1e0a4f0f87829dc2b1e098563289a19b9213910904ae830f42f5608b305356442695062f94f084d7fbc2ca5a1098fd282a3b821309c90b2987e7410ba0bd70f2f87aa419a6099f044e9faebec130add0bf46d82618021d9b0fad9cf63cc13860959f8698263d9216dd2bab618269e5230693c4b6e826171a4d28ed04c5ccc18d6342af504c20042c7a1fd5041a82033e4131ec90ae49e95ba4130aad05dab6143c4130a090b04a102384130c01064682a3419ea4fd0ee04c20042c7a0b990bcc831dc190a1fb8fa04c2c2c3e16088b0b9982acc2d6616f37af86102610021ec90635859ac2e660ab3059985bcc11e62f8504c06c0272fe2a00937a56402614a66c9b1a1568026190a97f11e72855ac16d61733055985dcc13e6b2f0e7f8c766c3bb61e410ac885ac3afe330210b4965fc6190a3679697869fc63c1a160d0f6087c841301bbf18642a97c3b7e30ad115f066fc62c7ab3f10f0685834120609cd69f86cfc6148655aae9f8c20042c7a0c3d37a598d7418d609bd0f9085ccc196a3f18f6f8c28ac2c560ab30b59bd7c62cd60cf362f8757c6a286e5f0caf8c2274fb01e5f18596a97c61a86d2f0e2f8ecbc4187985f186a19450ca36db9f18bdc855842d2208f8f4f8c317419d1a9f18b79827cc2e660ab30bb9832cc48aa1548f0f8f29043d91a1f1844eb194383e3789717a6607c62c7a161f18e0889e413799ef18f648797499ba16dd059463bc61616082b20db6dbc62e660ab30599b9bc648aa4336d378c7acca285c6f1864c897eda5e26883066576bc62f367e21052d7abc63af60b04d578c97eda5e20ccb38ba9450b65e3412b0f6474bc63d920a536e20877b5c9e20d290b328339c2aae08f7057b82bbc3dde1def0aa9a6104f1fe1f2525bf793c7f482a0f10f4e8285c3bae0c0f0b778597c2abe31c12e5f8f39414ca16a50652822bc8c3e086ed078c27242ca68fe17b3882e742f3a1f9d0b0b82f5c141e0d1f0f2f82d7d7ce20bb70532bedc4195e16a520037edc63f0ac571063782a242bc60c010f1e857c42ada15870ec385e1c17361f9b04ad8766c3f0e1e47051d877ec2dda1eed0464833243d0608d50b50875f4138a09d90f20715c63d920ca51e72ab14561220b290b0a9801c1002163d34ea859e414f21639051c9f98c2dfa08d943b082e8b7ce31ec904d289cd479cab09105949801dfba1f671e3c8baf443e4a15a504d285a94194ac0717d38c2e346b1dba71861d828ec17361f9b047d827ec5b758a71c138830ec14760b9b0fcd823edc4c209fb1edd609c6119216c90f8483224ec5609e161a88766c14b61de505cd8596c3df616fb16dd691c62ca643e5046482b8c1876093b22a682e6c12b61593047d82fec2c4e0a27224b92ab3c0e30a890489827b380e31ec904e48594d42621d794a30a6584520a0b290574adcc5576217650fb282b9c3aae15af0accaad0415125e9f057088a741591abb1cda0830041392d5b1052082ec42f621fb10feb858dc3b021657062b8566411920a3b22a687e6c177609fb1ea09262bab6309c90accbf2c5f7a292317f58858bc3e5e0aaf05448244db3821fa90fc885bc43aba43e50464981b415c60c3b0f2abd703fd6392314f58b6f443f5d9eb184e4beac414de15f10af1baac43f52e2610b9d82e6c18b60c3b042da4b83f5631e3d35f2876f525629d40f558c7e443bca1d5d128e891e4ec562821065d64ac615121f910ef282bc43aba606cfe58c57d417c2d8b10600827243c7a0a350b1a8287c165e0aad0f868781c160e0b9b0b2d834ec3c76424cec58c78f42ca6cf310b318798c14be1e6f0f578aee4155a7a4d044482b241876093b05cd8256c1a760a277d908d1039e6376eb3ecfacf842c5db73184e485edc192e08770f5b82adc3b4e15b7045b87cddfa620aad367f97f8522a287e10fd48ee143f2216b10f4285cdc57063884fe98c26dc17da09130af1b9f451a621d5d5e70634c61392e9310fc985e4cef5e0cd5128887ea42c4e1f9105f882e6c19760ce8f498c27242f8e1fc705cd87e6c1a760abb0fd487e452fa1a1318f64992a413921653057482b755042ce30f718cbf44155a9150e718ffe8540629b416618bef452462fa3105678593c65fe1e4efd18f5f442b3e169f0bd785cbc10a2159904c282a24825e5b5333e5648c63c7a16530b318798c10fa1e6f0f57bf204e73e0a89209799f2b986315f578188566417c2b8313b75b10c4fb3e164ee218c2614fb3ec5510f976e0c614be1ecf0f5782144155a) (ReplayFast.packedGroup 6 0xac97a74a6585f0320b131b3d7e0662c7a501f05d18b24c7541e81984e48276c3bb60b9b062d834ec2c76250cc80cef3a5f4e2ffe905c78293d5291ffe9e978bcfa4161a0cf57bf4829948eedcfe985c89219c2d61f7e9852fbafa417220a650451828bc3d0a16b137b68776d9a920c5b17d17afa61802f5690f20b8ba43b35f3e98600827243c7a165370f487c94b99aa1e948f482ab43e1a17fd0fdabd5a415920c3b0b1d82e6c18b61d9b0fad834ec2f761f870eed879043f5234410fa887a143f420c830ebe82ae412c6e070c8f4c297c8eede1e9d774bbba343d309c90f0382c1c1736165b069d878ec4a19eee98532be7435dd308010f1e8594c3cc60963052f82ab5a5d209410fdaa8ba43e1ac3d1049082c1c3d9e165b52b4878ec3d5e0a6533e574ba7ead2b5517174c29947521a2e984008260469c208e0fe74f73a579d3fa716684773a6c5e60b9f7d388297cc60e9149299d7d3a62e9e0985042896d4b29d32d0110f18323349d36d970b29713a79ad2ccc8c274c200417d61feb0b9982acc16661f0b39f9723a63c7a15910b9887f357ed21d7d0b09a4da469560aed0436833a37ed38f690f1e77da6180209db0f0385ac42f821f0cc7b4c7ff42ffa0c20dbb4c3004139215a30ecd834ec3d7617070b438771c3c821fa90ac685bd419a21edd2ef39bd3366d3a5690b1cb55a326d316530faa833543caa0815274185ac42ba61fcd04168344c3c65cd698430b4bc4c195f5698644ad6236ad31d917768755a728c21559274ca15a34ad394610aac821e30ad30801118082f0c2ab20ae5145485fac1a823878c4b4c3004195ad588d8b4c32b56e11d1698ec4a01a43bda0c1d5f34705a6139216b131538e5b37cd3ba690427be9a33cd316530ae982b8d4b41ce698599832cc3d6617330559826cc17d6a6698f4d87dad0cd3cb4905d17e9a77352da68dd34cd24d2311da698f6487a3c149e1f8f05338563c3b2e0a770ec7aa1a4520a0b296234b51a43e4a0c650fd28323c151e0ae50b0a85955e8d30ccb13b287b2ba8d350bb3ffd97ceca6765e48e234cba042e8e095b0f2d97f848f36d20934336a1a63e1e0985468487b245fc64f07055698cedd1a20ae93254601a6fa3eafa979a4bad24147a1e5d76846bea70f522f651482830f458eae7a93c4b9e92bcf531ec9056eae6a4165187a9e5d4a8ea414ce1f0f0ecb829ddc751aba9ec5482cdb9753a3a90ac762ea7c7521fa749d4a8ea414cd93a9ec548769bc753098541d468ea7ca123cd54cd460ea70d52cea95754ac6a4135a163d05298bf8ca03e0a3d061e82e8c106609cd057e90a0c101ac9095cd4c21a487cef208ccd4e2c24134a477348c4726a63b1e0a4f50f882e3b63530ab705db821dc2f6e15b7069bb71050a9208617754826db3d53ba2957947baa6cc96c550d754d8c8d2d51cea98400858f41732179928b3878db2d530c3d280f8337484e60ba2c354c20042c7a1d896c5482e642f320cf704078583c1a1eb8a9063bb710410f208610b52832943aee17770af2bb2a33953169d237f7b2a62b322d6b0b8a87c748396251105ea8201c140e0b9b062d8766c1a769bd0dc54c7c945e55d8a9868ea62a6180209c96794a4ca414221e110ff38799d8152086169788299b81530a6742a482f9c176a159904c282ab51c51af29d09487b239e530c0104e48310414820bb10bd8826a42b521fd70b1b8299566520cc9061d82e6c3c8e1d9742a4941cc15adb3298430b4bc43b2d9329cc94b38a4141e0d1f0f2f82d7c199e1f9f0532a34a410c2d2f10fc7634a62b32b9294ae4b1884195e15c50af2857c42bc6ba710b646e4a7bc52fa2904cf664a62dee0b6f04f785fbc19de154f771487a3d0a92de290fb7684a6f246c90904b4a7b2457461fd0ef14c5664130aee30f714c2185a5e21e8ee714fa8a514518e298b588576c3f360a870fa685d3413860c5d167682e8bf4532fe35ea46e8a7ad927922ed14c5b24ff3e096cf514c563d0a92f031040f628a618021e3d4c14831642cb2170f0bfb879dd70520a650acc8261410a20a777214a1524e3e61df70b529bdb42be20b76f214ddc2d8a920ba30efb8270cf365b8298430b4bc414ed982984d6a5725db92ffc905278297c3d9e1eaf04c2821942be28549334582e7bff938bc905328323c3e1e0b8f0427857c42bca08510acc826145fc616c9051e830ec18ba08a3646482e6cb76a088f0b4a87aed5b118bc98532a15259a12e3c97ae464f26155ad148f1e4e0f243e5e651f0b4f60f262b3209850428aa524b6a664d2f6e4c2185a5e20b8f0accad923eb93174f0fa785665529195c98f64858f414a62fe3280f828f4187a0ba348848b18c106616690ab49bc2c84e617330f4d85bf419fa084b055982d142e8a178b5b6467b2614e616730b9985acc15361e6b37856db26114a1d84eb64c59754d922fe3378569b2610021ec9054d8566c2e6609b30fd9829cc18d61df3061e9c22d85920b297a64877a416823e78e164c7ab415560ab327256f32610ee0b370adb826158aa2ccc98430b4bc41a6df4c9f3a485ccc1536c4c9040d9ec2c59d9c4c98b1e82e8cde160a6b3191822cc15fa0cfd21bf723261802165333e59072c18760a3b0b1d8574c17361f9b062d8308c3b360d3b043d879ec3bb60bf90afc8da8c15b228530abc79d262c7a16ab0f7582fac174617c3067e82bf42f59eb49852ebcd241479cb498b1e9602c14a5f3498b1e8294c18d61e6b0b9985acc2ad60a9b040d9e02b7a93163d061e828f42cba70c317ca73526180209c90b588b20413b61e4105cd833c4b0a1c54985f6a1527abe20b33065985ccc15660c6b27256a5262bea0aad6684829948eeebe48e8a4c261572a19149856a82c1c576ad048e0a4c350d9a12ae4931796f926b99a286d15f18eed4c395ae4985cf87b3c155a09851ef26d92610c20be13b158766c2f36085b0f2d82e6c3f360c5b04ad830ec197617c70b938211c2e7609270ba3bf125a5e2bbf105cfac123f89309c905278213c3e1ed4410fd487c251893)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f0b170e8272584f2d5f10efba81642e529679522c879dbecf31e850451855dbacf308995e3c659e62f2238110b588bf443c5a7126fd3cc20042ab20879274c859e413020b4106a0a58e42ef21d850fec879e3c4f30b2d163ab57c384f3086105f0b97c43bedbc798496b45a3b8f3367904d2ac0243ed62069122a631e62b3262f2fa3cc276c5dc2e478ea3cc2cb43ec2bbf0f23cc78f413b61ddb05ed82e6c18b6095b0b138209ceee9a879d8b48781c160e0b9b0b2d834ec2c4e0c271dc28944512d20ad55fdcfe4e418a5dfb9848987a24cbce1792d7dcc78f42baa0ad57bdcc214c18a6161316e165ee73772b6f15ddc69ee63c2e160f0f77824b5c211bbb98fd5859ac87559bb985d5831ac8755abb98400858f4106a0c3504f3875bc3c3e1f1f045e878757b72092d6c9c6f6e6143a092d56dc82694131dadb9e828ae4e415baad395cdc82b54130a7ffb0ea794cec183e0bc333946e6e6c60e0c1f339482f0c3a9e20cd0b9982d2c19960c6b0b2a820f419ca09e5062e87e15c8720a53459c876bc1412a8b90f6a8255515a2c2b90ef18584c132617230fa985a6c11660c0b0bf487945a5721e4b051285f643c460b04e95cc75ecd0220b9b048688f4b85731e3d052985c8c3ea6169b04598302c3c96091b0bf485f8c3ca21e23051285f64160a953905bd833d411ea1f9b1b198251c3af9a8b98529a57c4a5169f390b91a3ce43ea60b55054a85a6c4f2608b30f28822ac17999f39a985821d464a61f6d42e863ce614a617230fa985a6c11660c0b0f258246c2fd217e30f288788c144a64310bec82e6dd5e18b398600827243f4a09130b8aa57c4a5166d713ffd89c751fa21e414f28bb4e6b0521fa8d69cc7b242bd20bcd0455822cc2d36d358ca9cc2c142ef66811062d8331c3b05f9398571bfc237273993958b4764e65fc63deccc9ce25a415aa5e6ad49cf04e43baa4741069d822ec1736095b0be382c9d49d1c1398f1e9f72c2ca5fe398f648294c6c3a17230fa982a6c2e660c6b051e830f42cba3178cb1cc55642c89e63984e4ae0e43ade0b1f044f96b3418760a3b0b1d82e6c3f360c5b0ecd834ec10f61d7b047d8589c3ab60bbb0eed825e4a2e6a4394a1c85cc43f221fa90f118228c494a1dceca1cc2345c87308a30ee7690e618021e3d0f2082e4567b1b8398400858f50bb20b990bcc87e64174e0a97067b8583c1a1e5acd061d828ec2c76093b05cd87e6c18b6095b0ecd834ec11f60bfb0b138756c17761ddb0513a1f638fb34f43061e61f6618021e3d28b98944418ee0b8376ec85cc53bb21e4159ecc59d413e2bf690610994b43afa15d90bc287c0c2bc62eb8ceecc23445ad5edd98f648272412221f910fd482ba4cace177706528fbc43dca64a8c2ecf27643c2e17d766848f41458ead5f104277276748b20b8340ecb87643ede91d986a187a3bc3b30c01299d82ab5713181d9ad66824ec12b60a272ffd99403ddb30beb0b9982a6c6306389cfb6cf5b6589b20b8eeb6cc27242ca6a4d90456a536416ca17650fb2823942a9e08510b588276c2bb61ddb05cd87e6c18b61e8f0ecd82fec3cf6163b697882d84bd3e16f90afc9432c12b209c33e41a13a4174594d9948099db4b599a4d9c26cb1366be16d5f0c26cc27243d1e1f0f328096b3410a20c3b051d858ec17361f9b062d834ec2c4e0abb0eed8281c4a22d4410b9887ea42c320ad10f0c947d417a9f75984cf97c2dabe21f8ecbacc30043c8e174705cd8256c18761e5b0b6482b2413e269a8d5acc244c15120ac90f768a78c1875d359b7d58294b26b30cb30f599a02c156609b353347f566139215f566acad5641552db9905db7356613920ca96dcc82adb6ab39659043b85edc1626fa710adbaf3245eca9961690487a142e6e388505f585ccc135a161d2021745663e4a0ad50fd283194116e0d370f9bb4bc5dcb2fa715e647b96766d2a5690adb87f64155a915120a585cdb2cb309c90accae6642e52a4597d38b342414caca59792ca31643e9dca598556ab16314b3098560b47c966130a17910b588776c18b6163b0b6482b241912cd48de2cce21417d6173317ca8e27358b30a1f052fa154318b31f910b7887574deda16c90faa8c47348b32b8367cc711662de216c9051d858ec3f360c5b055d8776df4e217f7055687e443aba16b10faa833a340b3db9904338265c2dee0a0f0efb85664e24eaf9984d6b5e639f330ba30ee1bde662e46b799869193373af330b130532ba065f7321e7704c28bf43f73399610b0ebe063b7330c0104e4878f5733208410508858443c2209170f8b82f9c2b32f999055687cc413b615db0eed82e6c3f360c5b0f2382a1c1a0e859905da87c343e9a08f51e086166729d21e3cfcccfe9c43fcdb999860082725ad320a4105d885ec43fae1637056b856643e920c3b0f1d82e6c2cb61e47058399fddf4e21ed6f74cc78f4fede251106468b404e4e60852eb4cc27242ca6d09905ce85e743f3a085d068f8797c19a6099f0accbe9c43f3e0aad0532878f42b460bb56d14827c5c932f49905cd8781c190e09c7054682d343bfa1622fa4cc30043b361f8710f287903c933098517e8821442bb625630ba66e2666a822041196a6626618761e3b05cd8596c3b361e470583b7943a1339e1905b7827bc2fde1f6f0acc82995de320aad7d38833bbde33c7190564830ec3c760b9b0b2d8766c3c8e0b071740b08238e330c890544856bd063209850f4287a3c2a9e15cf0652a51843fb23885043c82fac16b21733194860c6618021e3d648c823d416eafa710677be4643c821d9b0f2d82e6c12b61e070ba3875f45d022d00fc8cc78f46a82cfe905c8877f443c216b0e48cc300582320b9b0ecd8790413e20c75334185b2382330c010f03b7da4191a25390f2067866180209c90f1e8566544320a350b1a824d4103e92190f868781c1a0ea1e905cd8316c15aa0d3b0fc38776c15621fa90f0cb48663e1216ecc90cc2ab5f4e20a1ed10cff3a520320b9f0acfbe9c42d3e0a652d66830ec173609c9069d87ea43e12) (ReplayFast.packedGroup 6 0x15a70ab3856650009be25fd1287ac4134e169704ab8575c2fae0c374b1290ca4112d96258acb832942d4a0a576a7c8215bf44befc54d128348d03e19a258f648294de04ab4250eb285f242d1ed5f10bb08be642d1ed5f105b0876e4166617330fd98562c3dd60beb0b488dc841745b425fc0cae093a84b0c0104e4821c4192e1f1d0b2b8566556b1b825d22290c2de6920beb1676830f42e66e3c4f812c58f5bf8a0c3d0635859ac2e660ab30ab5828acf51609bcefe2dc92db4899fc5f13c87a3bdf8bfbc50ee182e8c17d6081b0b9985acc16661e6b6af88c7042d1ef818fde2e8f1417d6081b0b9985acc16661e6b6af88c704147a0c3d0b47b8f167edaa444d1e2c58f4174622ed057ea77137b8b0ca50b52a53e33b8badc546e2b57c35b8b178f0b47a91131b8b0b330b99820ac18d6c7d8cae2c7b2414a60b1344e2826742b3a081704eb85f75938a0c850bc772716a706178ec4e2c7b2414a688c50b328799412ca1d650fb38339c3cae156f0577877bdd58a08850b47858f5c98a86c5597c858f412060d037c62858330d8b163d05b08e01416b232c0cd62da02c4601eac584a7b5315858a0cb70b47b9315c58a680b1c5078b1611de09ad38f970b1611321655066585b2c2e660ab30599823cc145678970aa4b2a141291d4c5864285a3b298b680b1176793163ed6bc8504d9a9bc3098b1f6304a27e31610561e2b0b99826cc16660c8b28a1829e3118bbc450b8287c14190a0a55652282df43d1e0c670acb8563c109e0a4f053387e3c3b2e0a77417c8223dce8a9e45069b79d1614ca15990f8eb951410c2762b0570827843b36179b042d8796d5a820b9b0fcd8316c12b60c3b065d85f1c2e4e08470493a3514171ead45c624b5105ead18d458b9a8783414560ab30b358d0abca8b1e3d0b29973343afa16130f11a31e4b59a0c83061d858ec69560b9b062d8564c15c60d3b0ebd8589c3bb60a070ae99fe8c6dc19e45d722b68253489ae458529a69142e66177305d5831ac147a0c3d16da8337412ba1f53165ab07c3b48b3f310b1e66916166616f33c4ba4a13948bb799492285ccc18d66183061e649162c7a156b10b6689162b86173529f9609162c7aea8505296f116135af844ee22c30043c7a16350f1a824d42bce0d1f0b8f82a7dfe0a1eb6f222c7a14111da445be8fb45a5c30984459866820abf08b2b83040087b241746be854ac282c643e3208990fcab6e1585f222ed0f58826c43b6209a70b4b8255c2eae15d70beb830dc112e0a65054e8e2842ad6173304258286c3ec6094540028215bb70b9d85170e820043c02f38517f1b0e13e70b8af9190282a6c2e6615cb0415a2a13870b163d057e8c33410560bab43426761614a6156b05b585ccc15660bab063587a6cac459585a1858fd343d920a9b0f4d85ccc15661773058582eac18d60cb3051e825743b92c1f17c0cb8617b152aba90f5b824dc192e8ba8df42c7b2414a60bc90b9187d4c15361733041582eac18d6b7990b1e88bb415fa868584ae82034139a17dced42c574c3fca9e68f542c7f4c3c064cdce542e9fc410018a858b1e826f43b6a0903040664a17dbe29bf0f142c20043d9209b10ad887924112dbc858ab587dac2e6609b30f59a3bc3990b08010ba0835042ef1b4858600878f42faa0a350b1a878d4126a157d0f7385d5c3dee171f054fbfc14190a158ef842c252c1a3617e30512642163ec61744f042fd8241651a0858f2e875a3810b0c6b04f9b8be3fe0b0a650f8e85664125ab70505c1a1744103e0d430ac76dc17440a0a1f170ebd8145fc62b830b2982e8d9f3209c30b918228c169e98a905e79b8b4175ec905041e8237410a2b5054202830ec14760b9b0fcd87e1c2c4e1d870576b081470a5b5058b29834ec167608bb05cd87e6c12b60c87042382c9c119a0aed0aae8e14b920b1ec90b1e8294c18ba1ddd6d14a2be43ea62c9d0638857c42dfa0cfd054d855a4165e173304528f9b3ec0b2fe3052985c8c3ea60a9b0b9982fac174609c36502828f417da081f67ccbc0c3940b0c5d69028207c17dafe38e902c2ab43e1a3d9505a668816171a4a0ae102c272415c61e6d062e82d74107a1fa9046eb4863980b0a530b2985f4c106615d3041e87f9415c60c5d05e9610166d8209c8fc02c30043c7a1e410b7a833441912b60911498320d6ed1b0058566a47e3a00b1f9704129b8b414ada005842b82b952c7180058af88578c8c3e8a70effcc2184ec561d9b0acb82e6c187697f9042b82195cff197f98b52ab243cff315f10af19187d04e187f9fefc87625cdf2ebf926b6b13a3d7f3fa710f5885a5c12ae17570aeb85f5c186e0cd70acca47e416eaeee8fefcfebe5a2d21eb104d385a5c12ae17570aeb85f5c186e0cd76cfca17e417860acd3394617e6172e91f904c2b07e3b3f3086130b58565bd3f31773047985ccc1566156b054d87fad0cd191f98b1e8b24c58426728e0fcc32b550f22e810f238351c2e8e0b9b062d8256c13b6173b0f2d8ee1582d196f9866e8e0abcdf309c904d3822a589d2a058fd7cc26dc3b4e0897064b824dc3d6ec4e97eac62be70e82092321396cbe6137a1dc305ac8f983c5f30a3d4f78830f385f3bcf91a8260be6110a0c850f876f3e62de609f30ef985ccc156609b305f582dac2b36e178ea7cc2a748c3d94f9840b8275c63820c6b0b35825ac2e660ab304d982ccc3a9609cb6af89752be1f31ded35f26c3e6cc96b558e87cc294c54fe1e150fa9683e615aa0a655e3c85edc3d6e087753bc856ddd6f209db05cd8766d89b209b72ff082ab5c6f1a7798696b4bc410c29b7904db9d92da2b19b79c9acb57c3d6f3cb79626c826db96f315f549bc82cdc5fa2092d627464de6125aa458f1bcc2c7522a1a3798b70b0d4386f309e94bdc60de62c2a0a090bf46f5e614f216790aaca5e43daf30c010f1e831642cb21697057b827dc181e0b0f4cbc82a74126e08996a3c82c743bed9979c4bc82c642b32bc79049b625e62fa2d679049bbd9e542f1917984568df43c2f30d2d4334685e6125a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5829632ac2444465586558f6482ba42b92abb8ed2aee9a5fb2aca54f52ae219588ca3678e52aef154166eb0f904c28d9e42ad61733512ac31accc96c551195d856db78ab169d73f2ac3e338ab1f670f2b825bc129e25fb066587b2c2e6616b30ab5a2c2410363679065b85c75bc5238a104777a156134a0ca50b52b439509cac8e5502a832dd532a1e2ed02aede5417062e810f238351c2e8e0b9b062d8256c1876173b0f2da83936f2bb3950be8b8d94166e664b7d7c8210c2c86367904c2b15442ad60b6b0adb85ccc1566c084d9cac77b55272f3257ecabebe46cf222797df27f6567dc67f0b6978776561002163d0f4082e642f32085905d382a5c11ee0901058085cf42ceea69564ca826942d4a1e370ebbaa6562d3af3e4e4cae92543b12ae9505c182615fd2a1fed058eb1545494a0bf6ff4ac2274c676a87948248768ced31ae95e978821e50e2a1f89058585c2c3e161fed484a69a5611320c99062a8d4142de617330bd982c2c5435aa958400858f43af28d150f4082e642f321f99042c82e9c152e08f7048085cf5c92a1f19064c87e546a0a16f30b9987ecc2b164d4af24af1255492bd7e50f1b712563b1209a5058ebdc555e2a0b836978821e50e2a1f89058585c2c3e1690958b99822cc1566b9a9054d8312c2f56161b0b3587fad1481af15f99294ced814a0bf6fb8ac7fb5154a87150be8af455762a17337d8a61c56fa3e0878fd8ac31ac5b69bb1586558d2d414d6166b045982acc10e61d8b0ee587aac2c361f0b04da87ee5ba2a1da35cf86f456171ac0a4ee8ac7b942cba1e71178ba58e411c58d15f672a3f941132f9150fb38795c12de25fb1cbca2c23f22b0b1d6c8a6e457b8f2d168ec8ac2005222a16815ef2baf956c2af325299db02942dad9115840087b253c2a0c810ff082045b7cad0657bcc6785774d2163d059eb88541a5efc155b0acba043c8e0b4705cd8596c3b761efb0be385bec2bc6bf4106008f27c12260be50bc282b142d8a1fc11ea07885615ca15594e0a82e0df82bf325299db0294183d9c1584d6a905414a698150635825ac2e6609b3054d8272df881a415986682c2c10960a1b0b3c87e252109981585299f47c147a0c3d043c9fe0c106617330fa98562c19960bab05f58266c2caa0ba30b59830148916098b173c63f97ebca87e50b5bb5f962d3a97e5a691aa4e3cfcb0b83549c69f96ade6474135a661f96f8d6a458fdf2d4cec7b9615b6edf2c562d3bca1d8af5f2c20043d9209b10ed8a8013e7cb462b367f8ba043c8e0d4705cd8316c1876173b2b156f79610960c4b4ef2c5ccc1166156b054d85fac6889f5e5840087b2414a61e650ab2875943ece1e5704b785f24196e169d757282c64193274ff189c878bc1406155947728d9e42ad617330fd98562c10961f790bbca58e4178620e0c772c58f5c94a3e6104778770c155a989904de85b242ad60c710b998212d2c71eae592fd8332c15961ecb0b99822cc2d66156b0ec58206c6cf297f1664288c05c8ca0d2318487b39618aa09a5065285a95a1cac8e54272a6394135e0cb74e54878bb09cb514b0ad382d9c8dfe1566cc72c5f44f8d6b0f8d472c2ab586c9c8e5844b8215c14ae614b237f743962d6e0d2f4e54876bb41cb17d11dc2bdd955ecab0f90b5b834bc2d3ae064d7b2c225c10ae614b70327dd96a29615a770328559b2ecb0a537db282dac15661e9b13367ed962c7a0b2304deb41955242158ad5b2c332c2d9617330559855ac6cf2dba4c9b2cf3846cf1e3658b4ea8d962b32c138e1b2c2275e64a30a4feb2c8fe42d95bd65852985d4c102e09d70ffb8587c12be178f0642b25945d020d47062d85cedb2ca1db70b4e95fdbb2cb08990496a2c2468a231c0e4b2c24b5a2c98965e93287f7444f23678e8b2e0594163208990edb85a758271816598e0831ac14d6166b0b99822cc15660b33054582e2c2ad68b090ec58312c3e1636790edb85a748c5608af0b52bc994119ede29163c85e7be4cb0ae57d3c6c996e176ba08e932c2265b74a30790fee689962ad60b6b0bb587dac2e660ab30b59826cc1616158b042587a2c3f161eb37d3c6519679da0800f232c5cb58de1a465b8f98253b88cb156b05b587dac2e660ab304d9829cc13e61eb32af962197a5e2ce6915ca6c196e3e61d4ee832c2d643b8608f8f032c2194e595a065b5d58570d4ba2382affd2f6e9415661e9b28b5a5e9448a9afa58bb982bcc2e6609b30ab582a6d774997a5859987acc2e6609b3058d87dad6e49bba5864dadc93b74b0cb3737866e961616088b0b9985acc2ad60a9b7c526ce96130a9178e9d2c2e341a5a0c8504a1b4bc5d3f2ce6915caa1fe3bb4b1ec90b798202dc109ada585298e9ac3c958da5b539878f3eb4b1e3d0f9c87e8419b60adb062d8596c2ef60c47058282a0c13d999a5c4d28d0ac2cd6e2091c726269610021ec91a15831ac14d6166b0b99822cc15660b330b798202c2fe608f373528282417121e210594b9c943e22a084f352c20043d921e4905a0859c413020b290b10bd823d54b16f30b259a523954bb4850f5b62a9610960c4b0b99822cc14d634b4f152c5bcc13e61df30b9982acc13660b1b05b58566d6e49aca58635859ac2e660ab30ab582a6c3e36b724f252c2f0c7cc1a4a58b91a4023894b1e3d0641a6293f14b089b5b926e296142a50755e2c6629611061fa0f452c766c10b60b9b062d830ec2e7647412d6664296165a8324f052f6a142ca5a0a5860ea0293814b0bc335d560297ca4a1f83052193ca42ad60b6b0b9982acc18d609f35e926dc9614a6d7f10fe987d4bce4b080104c082ccc2e6617b30bb99c4a3b64b0a9b0b9982fcbd64b0b455b6485d13964b1ec9152a8294be64b1e07058382e6c2cb616270613894457f718325840e8790dca49bd25d69285c643e32f524f692f34943d91ad25ea92830f39a4b1ee70bab82ca3ea4b1ec90633a5493aa4b0cdd266e654962b2e0b28f292e57143e4a0855062a82e557c4a17e10f5385e9c11ce1ee7060b8785c162e091d0633826942d4a) (ReplayFast.packedGroup 6 0xdc416bbaaac3411520be70ed385a7540b1ab0df9868235d9eea1eb6f986c2725f81ac30d0f948325c2d3ab998e186f3dd4176eb0f8fe86c27242f520ae70eab82dbc13de17ef065487a3d722a0ab70532a8435701a1f6f0b4ea64341706e10d684c664362d3a890d5486c2e35921bdf55195d6243619de1599299db87642baafe0cf086f5dd5b881a10d8430b97c417c21f6eff06c78f43c0e0b0705cd8596c3c8e0c277bdc6383618021e3d062c8596410ce09970b7b8283c14eeb915049b85665daf20d430efb8294c2d3a89791b3c82dacde960ab30f4d8c873841b0c85053bb7033f81b0ad756066f0375a128c0cee06c7a3c2b1e0a677a066b0362b3e0b9f7206630362beae524fa06c293c109e1d970fc7b1bd3c81b099f45fa6903614cafbf50527be037301ab80d8afa8350dca49980d85cfb3dd42d3a0b831b3c8210c2c861f9339cf855ac16d617c7051385ccc15660b9b04ad831ac13e61d9b069d824edc5f2e065324b8297d82921eaf571a879bbf7eb08610527aefc5a5e20b9f05c185a748a558bf58400b1bd41a02170104c7a9bd43fde0b130529b9dd410c296f50b5b826950bea0c3d04199fe0c3ea617330acd85dcc13661df35978617d618d6166b0b9982acc11e609490aa4b87d4bfc21e5b04ad85d1c5d0295f0f0fac31943f4a0d2f0ed7859c414123400ef7ac2724155a0bb5349585c343b1a5fc70ba682da43fe196f5853285a74e101a6f5e73a8294b8debcaf50afab94941706ad0906a1834dc3e3a8c78e57af83d42e0a1f05064282a142b2a1795042aa0be4111e1d8f0589b9dd4bfc27e6b0ecd8216c3cb60b9b062d8256c13b6173b0ba38ee145d02089d4af8831943f4a0c8f0547a6694171e08510556832c415a2e8d0f07ac2c4d41eb9b7573ba8763d722a09b70532b3dd41706664b53f273dd6cc96a459499482e35d7f1d775f52a8f1d53d51e775f51a87c9415aa16d50632829943f4af1b4cdbac2185bcea1d8f69bab45a4123ac5d1069b74dd62c7a1e3d0b2982e0dfcea1e230b018abcc16fa5fe10ecd85e6c10b61e5b05cd87e6c18b6095b0be385a9c124e17471288875f52be21f2504aa87e94151e1e1d0b098764c15c615d30f1982374187ae20931ae7f9d61a6e714b2d39779d7a5e208430b219e42b5ceb15f54052739d6ee02ea090415828ac2e660ab3054d859ac9e15c6758400858f43d021d9905cc85e6410b21fa7054b87a5c19ee1ef704078583c1a1e173d7e3a8321418edfc75ddda877b418ee98750430b4bc577e20b835824b17443c6e09a57904b702416161733755285ddc3f4a466acc3ac2c4def6a1e370ff683074134a15f7574aba8d417060c650fd2bc8243aee1777755285ccc1616084b050d8a0edb811f7b58532a5ed5b9aa15f6cbdac350c2b3280050ebb85a9452560878dddac31dc190a092d56da878dd876a1f25065285a942eee1d770acc87c74d7c9c3b5c38a8250c14ca0d430afb85a758ba2ea34d6dac7625a8f209a50afba1c541706094342da82185e812dc08c2dae075415aa1fa50bbb82c75e412eaa50b99831aca60df1b5cb5a876dc1a6e1f371f07822dc196e08970b5b8569c190a092d775ac5f4541f236790ab5ab8d42e66a255059b65ad63d920a53455ab0ad4133a159d040b8275c2c3e095f0bc78321512c98ab58fb38795c12de15ef0b478321556ca25fae15ac7b242c7a0a53479a82af410c60a63068b820dc189e166f0b5783214125a4def05c1bc825816a0b290504858549742164b0f258252c2e6608b3055985dcc8a6e1f330505b9a93816b08010f79827cd53e208b30559825c43c960cb33bd863cd610021ec9719a832043fc2081106338559c190a0b1d0496b2cd42cce93c9599a85f9b966b0ae50aacb6f942ef1b335efaa830f4f7f696f8f19af54d4190a0a850aca85e5505f2098f0acb8323c151e0b1d0496a4f25334a0b8eea9ac2005026a16810acb8215dc50a0a57058e85dcc11e617330559855ac153616cb687c8d9e4172e93c90b6b834b5d3f18135cf1a8263d0c6a092d7f1c678d72c6a092d5c8a6b8d62ad60b6b0b9982acc19961e9b687c658d6163a092d6904a9294183d8635844e824b500d20b835932a4123d46bbd6540ea8263c18ee0c670acb85a3c189e0b1d511ae08d41132a1d4c11ac24b513aa17050f82a0be4111e93c90600827242ca6d05143ea8ba043c8e094706a385d1c17361f9b062d8256c13b60cbb0403826ec2e7609270f2d894455faa1e41046888a4c3f520c950b4482f55b7e24c4cd7eac27242ca61d910b9882b44ff461fa90ae985f943be243f2c3eac30043c7a6d717a3cbcc952be2f5d50ac0833d411a285d10b98821d42f221d7d2985a0b543e720c950b44bd6956c120c6d05cd85f1d7e81f5d58600878f43c820c750ec8822342e6208f50568875f505aaaed10ef882e6c2ab6b568c4eae475543aad16905c1aa39323ab0b8f60eaa87572fca0d36e0eaec995a2d181d58b1e8294c190adcd50fd18298c16a60d17041b824b56dab0b1d496a8317de5aa0899062a8d4143f6e16f379f2b78a42e6616af0b678212ca359f2d5a6f782e0de64a533ac96ac2e35f9aa4def616ac768cd75582d5f69c82723f9ab08994bf287edbb9ab092d554ab7655e1aa08995a6ab5f94196db4d5bb25b93552fca15a6f26af135416ae2e1ce26af63557eaa350575c4b0be3b1abc8d5170e82e5dbc5216d6e46ac2cdd279215b6f86ac2005d0aa9c5577aa85a04172e0b1d3e94a4f242dadbf55cbf28225bbeab0c6b49b2bcd23deab080153aa832042cce0b1d49e485f9cd756e7558ae1bde634eab08010b1eb69543faa0c350ea782c7596aa93c9060f72d56171a098535d58270c419a17330595bf5542b32477751b27f556139216b76828af9545d02361d0f238351c2e8e1723045182e6c18b6095b0ee78276c2cf608070b9d831ec124e1e5b1288a455415d21fa90bf2988e322ab1ec904e482ca4405a0869632a879337cabf479432a87b241392361d0b918228c1652202d0ee7821a43c9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeed8b0482603bddb0a53041e83375964a1f530b38b6c943ad1b6ed85d3b19d3addb08014176832042fc21ea70f738305c162e15a70ef3b2bb4190a0c66e576c319c134acead0589b9dd410c23ce5061e83374dcb582edd476832154f1a84ed7a768225c134ae2854676cc3342ee5f4ede756ae45416261da7043b8325c176ea0f4c276f3ab413ce0b570fab8787c113e8bf4d476c263d91dbf0ed0acbb0833e1dba78d0533b43b62b2ef40cc876c57d5ded9e0ed844c829542b4e1eb70f1b832dc3b6e09376e667bdb7f2daf56d7db6834dc131e0c770acb8319c2d1ebc0cd3b6c766415ee09f7573a7edb6190af36d0ecc85e9c2d2e0af704fbae454126df36de9b6825bd4de9d36d8400858f59d5ab80d05cc85e6410b20ba70fd382a5c3d2e08f70f7ba35b6101eccacfab6c30742b4e08970f1b85adc196e0d3742b6c321589b1f96d8ffb8587c8156acad0edb7a5b7a0da15f5059687a3c14ee165367568563c131e0c7705278565c18ce178f044787c3c14ce0c4f0ecb87e3c2d1ec6f50ef6830741a6e0a650acca31e415c2762b56a08766c2f36085b05cd87e6c18b608070be385c9c16f6173b04938944518da16130bc982b8c2ba60a953fd1a369318db09c90f1eb3ab43afa354f0f71877f43fca0bd305ea82d7465c1d86d8f1e8594c2b46cead0b8185a8c11a6354ed836f3ab55a89d06d86278563c131e0c77053b8293c3d1e1597063385e3c3b1e088f0f878299c3b2e1f8f0b4782f842dc215e12ff08766c2f36085b0f2d82e6c3f360c5b04ad85f6c3b76167b0f038321c2b0e09c70be387eec16f60bc70b5385cec18f61f07049385d1dab5a092d7a06756b62ca6cead0ef68ba0450da251104aa85d5418ca1fa56fe682b353d5a3ab348d68584c15462a92c8d6c78f42ca615a36756875f42d461ee30469970a33d5bcead0568878c5d1a1cead8f1e8594c14fa167d0f698785c2fae160f0f7782c7c2cbe175f04968d5e5b99a8aad795672ab7a8f2a0a4c556f1364109df2add3dc82e35921a084ec956c26dc2d3e174f0532826b4bce616a5065285cbda9f217aed656c30751819ccad8687b82b3195b0bed5c067d2b615669188da56c2724191e08a505478244c151277af69f0ae2b63f5216f15238662b62bea88ad6978a42b503a988adf51a969cc1a6ed1694856c2e0c8cd5e0ad8b9ebf1d3415b1ec9671682ba42b92b92d060fb78b5a0a25fe10b70857843b361e5b61a882e6c12b60cbb0ba38ba048cd61755063287e941a5e1daf0b0a828242caa0ccb056585b2c2e6608b3055982a2c10e61d8b0b95823cc3e160a490638b94b43a9e0a910bc8ba7c43c99e52d85e185564406e1fb90ffc879e3725bae2d682897f842dc215e123358d2643b36085b61a882b5417360c5b04ed8781c190e1f076528778b615ba1d512d2e9b1ab5c5b68a71740738b76c5a0d2f0632b1f436c5b1ec9052987e14bfc216e10af08766c2f36085b0f2d82e6c3f360c5b04ad85f6c3b76167b0f038321c2b0e09c70be387eec16f616a70b9d831ec3e0e09270ba3894445d02466b57dc825542eaa1fa50ed7b7f34183e902d0b2a828543c2a1dcf7816821a444a9f02de1a882b443c463ab2c816c332c1396173304d982a6c6802096b22b577f36176a0aad6f7a85c343aba1ff12fe37df3617d617eb0b99822cc17160a9b06258586cf2d5fbcdc0ea82b542daa1755063287e941a5e1daf69048307cb80e1ec904e48294d139a1e950b7282b943a9e361d059482ba50caa0a09174085c8c3c8e0d470fa982e6c18b6169b04ed85cec11661fa9060588a4c3ca2f608c4e6c294d7d9a0beb040d85ccc2d660a9b0f6587d4c3c2a1654df66c7b241746230104e18753c2e4608a310668d8743b9e173305f98212c19960b2b050d859543ec616150594880b42ce21d690ba28244412b20bf90b3d879ec17361f9b069d8576d22a9dccd8400858f4163217190f8c8226419321d950fca83155ba9a1fd5041a830d413ce0b570fab875bc3c3e0b1f044f834042e020b3d0b5b8d414680209f30b9982acc3f6609730425820ac16560beb050d85e2c16260a6504c7bad357a9a0c1f3b80820344a02230105eea51943c99eb4d8589829957a9a77010406877b417da0b714002ac1941a5e15590fb1bac937a9b894d0ff777537cf1acd4d46a68255c5c39cd4d8aeb8b8731a9bb54d061b8b8736a9b2e1d040087b243d6209b10ad8876c4134e17d7044b82c4c14caf14d0afaa253617c281d4f8a6c335cfa56b80d05f6877b5000a08575e268218415c209e13b15ab2443b36179b042d8796c172e0b9b0fcd8316c12b6098556a0830ec197617c70b938211c124ef24d56a285b5be49b0b8d503288bb5049a17330ab582a6d0cd1824d84258286d0989bc4dad66830ec1476163b05cd87e6c18b60d3b0b1387c9c3bb60a071288ac135909a08b30f2585fac45da3f054122b4013909b0c4b0b0d9e7ac2c89b04d8b1e85b5d5f1a0beb0bf585ccc1166156b06258348c137a1f590b226be379f3208a305cb87e5c130ae0a53fd18da8bcf1b1597170e69e3618021e3d0bea828d42c6a15e70bab8235c16de0d1f0b8f82a7c5c3ad38dd746877b42b1efd8d5486bb634143dfd8d860eaefc43d6e08615a427b636103e0aad7ac6bba343d6df58d8ec4b45a5231209a5458482e0c6cf21643790482acc2e66170d0eb587dacfff609f30b6585dcc116609b3063287e95da4a1e4b0f5982cbc175e24553c357ba3617c2caa4d746c2c4df51a158f5c8aae0343d6e0be1040f79a363c7a16530b318798d4819fa8df78682e0d3e1ab9155c068d9e4108616430ab582dacde96173305598237419960c6b04f987a6c147a664b717c831759a12d48d7446b4c2417cdd48d860082724148215a90b1b8325daa820a653da5b43e5a849e88d8600878f5e11a0a356e227c237211a087705dba2fd3211b1e3d0b2982995be1a16630f3182b4df019df0de084a2fd33e1bae7547867bc37181ad1695386a3c3614ce0a4f0ac78213c3b2e1f8f507a69c361392) (ReplayFast.packedGroup 6 0x899052a87adddd1a87dcf43ef3ab5a97a092d69c6621f61286d07cf83ec2f8414cae1dce83ec2004143adba557d2a6e941566154904a4829e42cf21e9b0b6085c852f4a0980fbdec78f419061eb8ebdec30043c7a1d99062c859642f4e08670b4b8265c15ee09f7050785c3c14eedcbd7e5e857d5637a09430ad2a36f578f209370acc85c75a74a17f70496b11655f318dbd8f648218584f2d2f1049b834b4143adba57152abe95594a0ab304a487a6d2f4a688b7fd2b0de41651b1bdf6bc82e0c6cf2156b05b585dac2e660ab30b598212c19960c6b0f4d87e2c125a8e0d5c2e877b4126ecead613c85665157af4bd300385fdc176a3a771bdabd37416ed8abd8f3b82615257a7df30bfb64af61392085117e8ba0642e523810fe5ec77dc1a86ed78ee5ec7c94125a8e0d0532824dc143a885cfa5ec2ab5814a17f6ea5ec5c143e0a08850642829dc3b2e168f4c5e824b56dd998bd84c78299c18cee96d675682c4d3e7a0a650fc788c3c2b2e1f0f0ac7b46741a5a0b2d64d467cf6149e158f0fc7bdcf42b2ed73cfb9ef3ab42beaea34eb9ec763c165a80a55c2e877b5babac35cfd9ee1f759a7a1d8f4d9ec2cb5014af56d0ef68299c3f1ecead0acca0cf4149e8c7905c1a9163067b0a4f675687c3d18f2098505c1be9c5edb1cd3d8fb7b2f74165acaacda9ec3214123a08010f64b3ab5887a17e10ff08204411ce1ee7060b82c5c3bce0b2d77b6a9f95a27be8a504e48568c2bbacead0acca0014b59a97590ab3830ec1476163b659a82e6c3f360c5b0b33834ec3f0e162705538756c15761f270eed8281c130e0985452c89445b87ad23d8b56be0143b2209f1274185f342da2c8e90fd4770f6139216536756ace946d46d44170529fe8c3f5208d304ee85864733dc43d8f64b3ab50fbabbdd04d38255c2bae0c370ee4820a419ae7d2b0596a32b5deda15992d66830ec1476163b05cd87e6c18b60d3b0b1387c9c3bb60a071288b1f74171aeed957c671f77600a16d6c3eec207c165aa78cddeefaf7416269bdd8496ae173d7bbcbdd7bacacf7397bb1f6f0596a42952cb9b3ddc6eea0f74165ae5f179b687fd5c4f183dde75682f9c173e09b70acc824b548b20b833179637779d5ac5dd05c6b136417ce0b9f6cee826db8bbb092d626cb24342d3db9dd8596a32b3b3bb8c79049682e0d2559a9dd8f5887a9c3d2e15570fab8765d0ada0ad6f0eec57d55dbabedd0496a5375ddb9bedde75687a743baebd64f76efdb75adb9aedde75687d5c3c3eea34fb6ec2e9c11eec674eb6ec27259d5aeadd0f58856a43d4e15575c2e8f12c4036b75cf56ec27259d5aea35060b8575c15de0aa90fc7ae174190a0bb70be8b5a64170636790acc855ac2e660c6b70ecb5373e9bb0ae50638b9173a9bb77410fcf6537613921653675685c142baab75d751a87a74173a1f9d042e8305c2bae080f05778787c15521ea90669ae174176e17d16b4c82e0c130a0ccf47aeb02943f3d8f5de75682e34fd75b75d84e4878f42ca6cead0f58856a43d4e1e970aab8775d70ba3c4b061d824ec1736095b0f238589c144e2e8124e59acfb86bbcead053387e3d18f20d36eeaec293c3b2e0a6706008568c2bbacead417c8223c3f1e0d370accad9742bea5acd7452830ec1476163b05cd87e6c18b61f5b069d8589c15761ddb05038261d82d2251157ea87904191208d1625288a4c6d46b7690b566d9779d5a82350ec765976139217a905738755c16de17ef055b82995163a1ded552eec974171ae25d648687a3b64bb8c5d0fb7a8975c4bb0c850f476897723b2bc5d0430b97c43d1dbc5d8acca7f159d5a154f04c2bdb6398bb1d79731c631762bea1e8f0642bf43417c2c45cf22ec5a95a1f2f85ce22eff65474aecd58fc2ec76152c71b85d8ec4b4674190a09a5442e875bd74d1885dc876ae9a41002163d675685f543faa0835061a8279c3eae09f70f0f8227c1a021701059e87fbd09da1ded0ff6bef3410c2a0ad0672b4144bfc21d9b042d8796c17360c5b04ad832ec2f8e173b049385d1c4a222e813a45abee418ca1fa50697a58743b5e0ae50b728307c3a9e20cd659285ccc2ee60c6b041e831749c3209c9675682ba41412e8d10fd48292416629ed0e8ceeec74131ecead0f47aac743bda0a7705278299c3b2e1f8f0ac78763d4e3a1f25056a87b5418caa1090647bdc742fa2d20905c7b0755e63a15950bca879742ce20801784e85e25a93a0c6b0535859ac2e6608b3055982ccc2fe6a0850f888260412420d230b91bc213a93b0801041eb7bb419ba1f1118c182a6c3d361733055985ecc19c209210691bc213e13b909d6f76ba7b41079909d8400831ac14d6166b0b99822cc15660b330bf9823cd410a3c2d0f88afbb3ee3be21d68b482e0d2c3ab26505c769c779d5aa2350430b88753159bb1dc876830754eda1d6f458e6ac77addac20d470662c77841afd0cf98ec20043d92cead0f47829dc149e0a670ecb87e3c2b1e098f4876b23b43b1e1ded0ff6b7875046abc1d0f9282b5418caa1090be8b4824191e0b8f60ea822142b2abe1d0bc4a51941a821fb30b9982ccc2de6dda504c082d441651be1de592a4fb3bc3bcead0430b8875a2d298ad05c187b5418ca921d4b0ef3ab42bc25fe10ecd8216c3cb60b9b062d8256c2fb61e0706438561c2f8e1f070ba3b7f33243ba21d05c7788762e0a821cd10ec2b5583aa821d8f8282215a0d9bc1de756a08d43e4a0ad50632a8424191ed20905c7b07542f2acb25040087b25afda083d0635829ac2cd61733045982acc166616f304058312c2e56161b047982ca506f20a0905a88260412e20a490fa085d043a9a17450ae187d8bafdbe7ed53f6b45a3cfdbb26553f6c7c143bba0a53069185c8c3ea6ada5101685a6c11660c0b06858246c2fc639f2c9f6f37b4107a20cd0b9987ecc2ee60a9104b885c8c14920a091016737b63d920c6b0535859ac2e6608b3055985bcc10e608f3059482a441412097105247a7b610020a53066eb2c943ea61f11054d87a6c2e660ab30bb9832cc785a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73e51288a31e55606166edf91c20059d5a0b130532bdcf43b3e0b2d6d91877b417da9b2305c1a0014189e16af28a19a5d42cf1db23c2f88313b3647cead0ef69ad3356471fb7062782f841a861d9ed991c24b49bde0b83619182e3585a9c323e7568317c569e1d9f06278250d22460be12ff0857843b36085b0f2d82e6c18b6095b0bed8781c190e15870be387c1c124e174712888ceb59d5a0c65044eb7f332247cead73baadb543bda9d08c091c3214189dfe23c8e1a788c190a9d42cf11c24b5c1da9a7d5ae1a188c102e09d70b0f8c7043b6e166b7a5685e3b0c4708010f64b3ab520461f01064087f8410221e290f538305c162e15a70ef3b5bb43bda0c676b3ea708da412b022ce11f3ab4bfc215e10ecd8216c3cb60b9b062d8256c2fb61e0706438561c2f8e1f07049385d1c4a222e813a4583195bf9ab0238bf3b9d549a5190238589b270dff860b5704b7aa70bff87f7c30f2b832dc2d1e8b0904d285ccc199625fafbe1f5bb43bdadbc375e1821850f868ced6cfc61f0f70ba0d37152ba5fc3b7870c375c2e821dbd787cead71e18575c19aef73d056ab4824fa5216d6f1e1f3ab570ba09b705db834ddee7ac67d0f9282b5418ca1fa50f9bbbad4116db5c38400858f59d5a1e8105cc85e6410b20ba7054b87a5c11ee1ff746b66a70f70ba16b6e4e1c7ac43d4e15570eebae174192d91c38600827243b12bcc305d885ec42b521ea70f4b8555c3bae163751a1b3ab42b32c2c30f16834b4165a1ed7056b82f8414ca169d0ba4830ec3c76093b05cd8596c12b61e470b1382c1c144eee98e161f73341626b34354ee6f30e2ca60b130532b9d0c15a60b17061b8343c3bde089f0aafa8d0c2fa215990496b7335cd1a1ded0527b230d26860b9ee461c57d417c2b0f905c18d9e4bff6156b0be38289c2e660b9b04ad831ac3b360d3b049d9cb2cc92e1eaf0f37ab8d55c926086f3a1c566586861e9d060b8575c101e0aef0f0fa8d0c3f1e092d6e66b4d0d6687169d783e74d0e133e9343da9e8218577e1a343852ab52f38687dc7d7e218763c165aad434ea1c29542f1ed4bcd6a1c31dd9d5a098f0acb8319c2d1e178f6e66a6cf55cea9d7d04308278415c2762b0ef682fb43b36179b042d8796d60928c7905cd87e6c18b6095b4002830ec19760ac70be385c9c3f760b7b042382f1c2e760c7b049385d1c191e25115581bdef4151e686705c682b3560dab6496c36825e5e8d2b8a5153f8223dc88a0c150f027f10e2c7acead0642a380c2e321f190eca87e5418aa7d2b5c2187af42dce096f0b0faf534165adcccdc21c20042c7acc83702182e642f320ba7054b823dc10f25a931a827810e10021ec96756bb60c3fc208110608878a43bce0b2d4ae2877b518f280050ab3b2cd42cce0985689e8278415c2762b56a08766c2f36085b0f2d82e6c3f360c5b04ad830ec197617c70b938211c124eb06d0bf3a8915ef31ed83849687b2414a6cead6ea6855943aca1e570bb7a571573ba1ded463ca00143c5ee183523285564700a3e6105b08770c2cf25a1376417860e11de9ac54a628253dd90608b30b85aaa0dd14a97592d66830ec1476163b05cd87e6c18b60d3b0fc38589c154e1d5b055d8776c130eecfcd541f3ab410c2762b053cb59443b3617d904d782e6c122677af6d7882b1c2f8e0b5555817b20e2c361f6334d67320e2c7a0a53675685d4c102e09d70ffb87a7c165a95c50ef6a31e5000a08af598182184ec561d9b042d8796c17360c5b04ad8201c158e17c70b9385cec124e17471288aac0c10de89036b2885e7c16169ac54a6285ccc119e156b04c2826f414060b23463687f3b560709c96756b7ee41512b8acd981f3ab5d14a97592d66830ec1476163b0f1d824ec17361f9b062d8596c12b60d3b0fc38589c154e1d5b055d8776c130e1ec70513894453c0689030bcfbb3f5358a08cec481c58f4171ade030aaca8994700a0b615ebc87c2c15661feb13507780eedc608cecf01c27259d5adfb91560994b31c07fa03040b87fdc2c3e1e9f653e82cb4132a0b955ee27e80f9d5aea7d4a01832942d4a92035ea6834bc3b5e0b2d787cbcdb32407ac0374bead4f4ec56bc03066bab7f378070b2d06a1ae0343bda977cd601f3ab43bce0b670ab382cb5e1f2b80cca01c20043d921e3d0b29b3ab507fa0c810ff0820443c520bc906148779d6a7ad67d3e9582cb5701a08613b15877b43b36085b0f2da31e5000a0b9b062d8256c2ace167b040385f1c2e4e173b063d8249c2e8e97f912888599cdcb617d30ae982b8c3fca17930f81875f518da1dfd0ffe995ab07fb95fd0bb787fbc19aeb53d3b15ab7f6125acead507ab13a43bda0b831436657f61002163d675682cb41a86f36d0ef682fb56efa1fd5041a830d416ae096f068082cf518f280050697a3df5d14a97592d66830ec1476163b05cd87e6c18b60d3b047d82fec3f0e162705538756c15761f270eed8261c170a2511687e8307da9faecfd0ea782f0c46020ae529f985fac2caa0c910459bdf342ae60b70f67ec27242b4615dd675682615a47ac168ea7ec294d9d5a0ccb0f658272c2e6616b304d982a6c1036096b0fa982e8c460209c366028753ba1fb0b8d58328556598ba15550f4297a7c3b9e1daf050a87f6454fefd65043c63df610c2844512806ddf72efa1e57557865df79d5ab53d043082784ec56e5f10ecd85e6c10b61e5b6ffc82e6c3f360c5b04adb1f74172e0c3b065d85f1c2e4e0847049385d1d60d99d7d85968319c2f1eea7d0b478263d9d5a15976876a6cf43bda762b463c8766c2f36085b60be8296bd2fbcead0accb71f42d1e176f0b5282cb5a6da1e2f0ef6a001382fb0b9b0fcd8316c2cb680055a56830ec2f8e17fb049385bec3e12b848eb3ec26143d0a16674bb28259b8cfb16d504cc85a65ee7a15e151bc669f6165a90ecf53ec57dc165af6dce53ec7b2414a6099d0ace8275c3fee161f0aafb71f43d3e0b2d64e2820f3b8fb0be17b9e671f618021e3d0bea828d42c6a1ee70bab87bdc2ade091f064f82a7dd0fa) (ReplayFast.packedGroup 3 0xaf7060782c3d46862e1d6bde7ee8e180209c97f5187e04108217e105d48269c3f4e0ce704f38285c2e2e1f1751a185f454b4608615ad182f843b4e0a67044c8269510fa9bdcdad1c2f9c165adccd72f88299b4b470b130496b733570ba1da70532a868d83460b8305338d9e42ad6173306359646d9d5aa8e4d0d1ed4f5f679c1a38afa85a75cdf1fea3cf518235c1a3e9c7ccf51c58f414a6fe23055e85af42f461fa304318298c3aa60b53068b820dc146e1d5f4091b3ab566460b190b8c87c6411321d950fca831546a0a1fb70b7987bcc13e61733045982acc12e60b0b042582dcc3c960cb35f918218556460c4f05f09d8ac3b3e1d9b042d8f83c165a8ef105cd8316c3bda0ac70be385cec124e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xda63fbd18599411ce0957067b85bdc3ade16ef05f7a018d9a7a17d17bd1824b43d1ef7a3443182adc17c2169d04e4bde8c2f521665047382b9c12ae1d57067b85bdc3ade0b6f0b7782fbc2fdefd5904a1aa97310c7f7a30b328239c12ae0cf70eb785bbc17deba68c031fde8c2cca08e7067b85bdc16de16ef05f7824b5b999f7a3fdd185e9c2d2e) (ReplayFast.packedGroup 0 0xf7a3712ebde8db4c6e663044c82994156de663fbd187a3def460a65055b824b510c5))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 111, 113, 124, 128, 145, 168, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h106, h111, h113, h124, h128, h145, h168, h193, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b62 b64 b72 b84 b96 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
