import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4342021)) (.fork (leaf 4374789) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (.fork (leaf 4342023) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (leaf 22541129293829))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177)) (.fork (leaf 31338833059849) (leaf 57729259741193))) (.fork (.fork (leaf 4342025) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958528860065840054278) (leaf 61028197326863))) (.fork (.fork (leaf 4260111) (leaf 18143082831881)) (.fork (leaf 79717881487369) (leaf 79720028971017))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 64327134912533))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 18143619768329)))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 84114854322197) (leaf 48932092846101))) (.fork (.fork (leaf 84114854322185) (leaf 84116465000473)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (.fork (leaf 33537319477275) (leaf 51129505521691)) (.fork (leaf 51129237069845) (leaf 18144022454295)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732817) (leaf 35736342700049))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)) (.fork (leaf 4227361) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 31338833158153)) (.fork (leaf 57728185999397) (leaf 57728185999369)))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (leaf 4260137))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4374825) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 742796666782183246296282071052) (leaf 4227373))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4210995))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4358453) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 4210999)) (.fork (leaf 4358455) (leaf 35737953558581))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 69823350956091))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 70927023349823)) (.fork (leaf 70922862583865) (leaf 70922862567481)))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 64] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)) (.fork (leaf 51132995575877) (leaf 4342085))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205662003570263212038)) (.fork (leaf 44535523123271) (leaf 48934106505287)))) (.fork (.fork (.fork (leaf 4211015) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 58829979623499)) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (.fork (leaf 44535523155985) (leaf 62127843434569))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 48934106603603) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214507540) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 4211031)) (.fork (leaf 4342103) (leaf 48934106603593))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 48933972287513)) (.fork (leaf 851768033450251791294591041560) (leaf 4342105))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 67626072629275) (leaf 68725718605901)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725718556749)) (.fork (leaf 861672762837928402911926845468) (leaf 4227421))) (.fork (.fork (leaf 4325725) (leaf 4342109)) (.fork (leaf 69825364451407) (leaf 69825364418639))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 4366867)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 55531981545509))) (.fork (.fork (leaf 61029942616163) (leaf 62129454243881)) (.fork (leaf 62129454227497) (leaf 62129453998121))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 62129856913489) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555315) (leaf 64329148440629)) (.fork (leaf 68727329300565) (leaf 69826975260727))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 69827243696219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 70927023824959))) (.fork (.fork (leaf 69827243663423) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 101716168220809) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 4407695)) (.fork (leaf 4456847) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 118208171548823)) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)))) (.fork (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627)))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 122608365592731) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4440501))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 105015911276699)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 139100905906333))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))) (.fork (.fork (leaf 4555199) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108040133912984830020)))) (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4587979) (leaf 122609439662223))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (.fork (leaf 4407759) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 123709890961621) (leaf 4440533)) (.fork (leaf 4473301) (leaf 135804653068487)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068375)) (.fork (leaf 135804116066455) (leaf 123709622509781))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (leaf 119311441666201))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 141303956119769) (leaf 122610379350171)) (.fork (leaf 138003542139035) (leaf 138003676356763))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218653)) (.fork (leaf 141304224555229) (leaf 123710025195727)))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (.fork (leaf 4456927) (leaf 123710025212065)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4588003) (leaf 134705812644067))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134705544192197) (leaf 135805324288227))) (.fork (.fork (leaf 135805190037703) (leaf 136904835915977)) (.fork (leaf 136904835899593) (leaf 1208302022488926717672722595944)))) (.fork (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 139104127639725) (leaf 139104127590573)) (.fork (leaf 4530727) (leaf 138005287166179))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 1242968575345848894931856703606) (leaf 4456951)))) (.fork (.fork (.fork (leaf 4522487) (leaf 4588023)) (.fork (leaf 141303956300021) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (leaf 139105066770555))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (leaf 4465183))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1384489) (leaf 1450033))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (leaf 84122370514961))) (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 117107719839761) (leaf 137998441078801))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416558759961) (leaf 137998977949721)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 9866182672))) (.fork (.fork (leaf 10939924496) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 138548129792016) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 16912638076))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 13422362659)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 16912449571) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092)))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 113261912113206))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 138551887888456) (leaf 138552290541646))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2482187))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (.fork (leaf 2727947) (leaf 3022859)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3940491))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 27448705040) (leaf 29327753232)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 31072583696) (leaf 32280543248))) (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2433171))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 38 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 3022995) (leaf 3121299))) (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3580051) (leaf 3678355)))) (.fork (.fork (.fork (leaf 3940499) (leaf 4137107)) (.fork (leaf 2236451) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2727971) (leaf 3022883)) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (.fork (leaf 3350691) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3940515) (leaf 4136995)) (.fork (leaf 4137123) (leaf 19932807220))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335460404) (leaf 20872331316)) (.fork (leaf 21543419956) (leaf 22348726324))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (leaf 27448999988)))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 32280838196) (leaf 33891450932))) (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 21543436342) (leaf 22348742710))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 26 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22885613622) (leaf 24764661814)) (.fork (leaf 25569968182) (leaf 25704185910))) (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 30133370934) (leaf 30670241846)))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33891467318)) (.fork (leaf 17516986432) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 20738211904) (leaf 20872429632))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 41 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22348824640)) (.fork (leaf 22483042368) (leaf 23019913280))) (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 30133452864)))) (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 33891549248) (leaf 2236483))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2531395))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2728003))) (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723)))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 19932971080))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 22348890184) (leaf 24764809288))) (.fork (.fork (leaf 26912292936) (leaf 30133518408)) (.fork (leaf 33891614792) (leaf 34160050248)))) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 20872544334))) (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25704382542) (leaf 26912342094))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 62 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 30133567566)) (.fork (leaf 30670438478) (leaf 32281051214))) (.fork (.fork (leaf 33891663950) (leaf 19933069396)) (.fork (leaf 20872593492) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 27449262164) (leaf 30133616724))) (.fork (.fork (leaf 32281100372) (leaf 33891713108)) (.fork (leaf 19933085782) (leaf 24764923990))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 26 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 18322784380)) (.fork (leaf 19933397116) (leaf 20336050300))) (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (leaf 22349316220)))) (.fork (.fork (.fork (leaf 22483533948) (leaf 24765235324)) (.fork (leaf 26912718972) (leaf 27449589884))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 32281428092) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4342021)) (.fork (leaf 4374789) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (.fork (leaf 4342023) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177)) (.fork (leaf 31338833059849) (leaf 57729259741193))) (.fork (.fork (leaf 4342025) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958528860065840054278) (leaf 61028197326863))) (.fork (.fork (leaf 4260111) (leaf 18143082831881)) (.fork (leaf 79717881487369) (leaf 79720028971017))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 64327134912533))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 18143619768329)))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 84114854322197) (leaf 48932092846101))) (.fork (.fork (leaf 84114854322185) (leaf 84116465000473)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 18143888236565))) (.fork (.fork (leaf 33537319477275) (leaf 51129505521691)) (.fork (leaf 51129237069845) (leaf 18144022454295)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 713101823203226734181224775704)) (.fork (leaf 4227361) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 31338833158153)) (.fork (leaf 57728185999397) (leaf 57728185999369)))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4374825) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 742796666782183246296282071052) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4358453) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 4210999)) (.fork (leaf 4358455) (leaf 35737953558581))))) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 69823350956091)))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 70927023349823)) (.fork (leaf 70922862583865) (leaf 70922862567481)))) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 46734143692805) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)) (.fork (leaf 51132995575877) (leaf 4342085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 807196751205662003570263212038)) (.fork (leaf 44535523123271) (leaf 48934106505287)))) (.fork (.fork (.fork (leaf 4211015) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 58829979623499)) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (.fork (leaf 44535523155985) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (leaf 44535523123217) (leaf 62127843434513)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 63227757764691)))) (.fork (.fork (.fork (leaf 48934106603603) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214507540) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 4211031)) (.fork (leaf 4342103) (leaf 48934106603593))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 48933972287513)) (.fork (leaf 851768033450251791294591041560) (leaf 4342105))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 67626072629275) (leaf 68725718605901)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725718556749)) (.fork (leaf 861672762837928402911926845468) (leaf 4227421))) (.fork (.fork (leaf 4325725) (leaf 4342109)) (.fork (leaf 69825364451407) (leaf 69825364418639))))) (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 4366867)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 55531981545509))) (.fork (.fork (leaf 61029942616163) (leaf 62129454243881)) (.fork (leaf 62129454227497) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (.fork (leaf 62129856913489) (leaf 70926084153425)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555315) (leaf 64329148440629)) (.fork (leaf 68727329300565) (leaf 69826975260727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 4301323))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068411)) (.fork (leaf 137997098901619) (leaf 68727732002875))) (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 69827243696219))))) (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 69827243630651))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403)))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 70927023824959))) (.fork (.fork (leaf 69827243663423) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))))) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 101716168220809) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 4407695)) (.fork (leaf 4456847) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 118208171548823)) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)))) (.fork (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627)))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 122608365592731) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))))) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4571573)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 105015911276699)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 139100905906333))))) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))) (.fork (.fork (leaf 4555199) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108040133912984830020)))) (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4587979) (leaf 122609439662223))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (.fork (leaf 4407759) (leaf 123709085573321)) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 123709890961621) (leaf 4440533)) (.fork (leaf 4473301) (leaf 135804653068487)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068375)) (.fork (leaf 135804116066455) (leaf 123709622509781))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043081) (leaf 119311441666201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 141303956119769) (leaf 122610379350171)) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218653)) (.fork (leaf 141304224555229) (leaf 123710025195727)))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (.fork (leaf 4456927) (leaf 123710025212065)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4588003) (leaf 134705812644067))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134705544192197) (leaf 135805324288227))) (.fork (.fork (leaf 135805190037703) (leaf 136904835915977)) (.fork (leaf 136904835899593) (leaf 1208302022488926717672722595944)))) (.fork (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 139104127639725) (leaf 139104127590573)) (.fork (leaf 4530727) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 1242968575345848894931856703606) (leaf 4456951)))) (.fork (.fork (.fork (leaf 4522487) (leaf 4588023)) (.fork (leaf 141303956300021) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (leaf 139105066770555))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1384489) (leaf 1450033))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (leaf 84122370514961))) (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 117107719839761) (leaf 137998441078801))))) (.fork (.fork (.fork (.fork (leaf 98416558759961) (leaf 137998977949721)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 9866182672))) (.fork (.fork (leaf 10939924496) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216)))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 138548129792016) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 16912638076))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 13422362659)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 16912449571) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092)))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 138550679928886) (leaf 12885450816))) (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 138551887888456) (leaf 138552290541646))))) (.fork (.fork (.fork (.fork (leaf 2236427) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2482187))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (.fork (leaf 2727947) (leaf 3022859)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3350667) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3940491)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 20335165456) (leaf 20737818640))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 27448705040) (leaf 29327753232)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 31072583696) (leaf 32280543248))) (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2433171))))) (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 3022995) (leaf 3121299))) (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3580051) (leaf 3678355)))) (.fork (.fork (.fork (leaf 3940499) (leaf 4137107)) (.fork (leaf 2236451) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2482211) (leaf 2531363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2727971) (leaf 3022883)) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (.fork (leaf 3350691) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 3940515) (leaf 4136995)) (.fork (leaf 4137123) (leaf 19932807220))))) (.fork (.fork (.fork (.fork (leaf 20335460404) (leaf 20872331316)) (.fork (leaf 21543419956) (leaf 22348726324))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 26912129076) (leaf 27448999988)))) (.fork (.fork (.fork (leaf 30133354548) (leaf 30670225460)) (.fork (leaf 32280838196) (leaf 33891450932))) (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 21543436342) (leaf 22348742710)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22885613622) (leaf 24764661814)) (.fork (leaf 25569968182) (leaf 25704185910))) (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 30133370934) (leaf 30670241846)))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33891467318)) (.fork (leaf 17516986432) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 20335558720)) (.fork (leaf 20738211904) (leaf 20872429632))))) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22348824640)) (.fork (leaf 22483042368) (leaf 23019913280))) (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 30133452864)))) (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 33891549248) (leaf 2236483))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2531395))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2728003))) (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723)))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 19932971080))))) (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 22348890184) (leaf 24764809288))) (.fork (.fork (leaf 26912292936) (leaf 30133518408)) (.fork (leaf 33891614792) (leaf 34160050248)))) (.fork (.fork (.fork (leaf 18322407502) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 20872544334))) (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 25704382542) (leaf 26912342094)))))) (.fork (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 30133567566)) (.fork (leaf 30670438478) (leaf 32281051214))) (.fork (.fork (leaf 33891663950) (leaf 19933069396)) (.fork (leaf 20872593492) (leaf 21543682132)))) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 27449262164) (leaf 30133616724))) (.fork (.fork (leaf 32281100372) (leaf 33891713108)) (.fork (leaf 19933085782) (leaf 24764923990))))) (.fork (.fork (.fork (.fork (leaf 30133633110) (leaf 18322784380)) (.fork (leaf 19933397116) (leaf 20336050300))) (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (leaf 22349316220)))) (.fork (.fork (.fork (leaf 22483533948) (leaf 24765235324)) (.fork (leaf 26912718972) (leaf 27449589884))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 32281428092) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,3644650234838872628229737811970,36348583872420101510567642270797840,337644439144631823594504201035474407443,26611551472501694385986224773140501,36348583872420101510567642270568470,200727545178449032575217684647669960729,29856964834787578064664681736736795,2795589178279578608743152335584827031729545696354209435680,180786690887057399296261342489443831842,32886730854116157514563312765433374896712696565798,25151990491887668129870123727786024,334986226631124635566015799560618381353,2177945403340812686520137377560824216293427,22068687851214777970012097658523703,204715716399240931661029344854877540409,43567269502090665129625028923592763,196739373710084838569004015051107209298,4753999269073820604872522731603,3169205089899514502266808701012,139864739925,271180767299607057586199107654264819799,334986226631124635566015735788138664024,3644650234838908665822849798235,337644682622678749505226878858565652573,24989711405599679413259709092335711,147387617376,42269670743487100654289191162679394,26449559607646075569163022626820197,146314006631,139865002088,149533528169,136650199147,146311647340,146312695917,334985983202574757716887362800646361198,3644632100508856551023087980655,3288099320137791868688260272240,3288099321908733349556975439985,3268289863133344097525284802674,47375869029320258097267,212692057929625910616795628322530791541,2206991148294064896001969964121238533673771585601999573113,26611640623527778859129845882032251,220668398984603230484223859161219600510,196739374274607258476056057037340283015,24015492156778941549673108508283019,24015492156778941693797094019338380,1644360053834124851057981014944967000494221,196739374185455023761037313553412001935,24016036828635119678110564402598033,209004190203027195483829063202642501465242642108880671530757198028,26936109646286007343011323707789531,1807715528376092308027882575648795357778141,43162096766047774152942870219264265,2896553964591018391556215411051490582794506,24989711368122979023220606944547103,751328401830199965595201289394025873053751355124289866,220668398865760987745790957904384790906,43242750948432238402841872903016845,180786690857339584946068513693184037273,29856964834787578064664690595205541,29858083935000943687662457752916428,271180037251692689122488069898568995277,271179793743935201531046476141237637582,1646049912128663529669304914831931253920597368668356861448162617003008467415323808670142829007,201928473636963070779251708683366481415373673042482503356675745764334882509483421689647568,203917766582602217789638938576438246743796082994469415845008455066899347456251533754405329,191982008908767335727585232748253121656367419355342507011849358637660702283880474250351058,1898642373194265797923792307657622601927549994347486802758572499709031109154657709063320932819,265862476172014914599720371986606068180,4753999269073712500876392763861,29856974723800044570451421764784601,289791500535351403257753963260164870619,68633302731403246512841360625677976018110492386083934008481572805672081263080894939631206026699903453,180786691213871151963536491380830638558,289791500822561956476607493682885169631,4536095224758220198756466627040,22068687848796335998934887491473890,212692057483966287548203083734434746852,1644360048722908113336188652890461175058917,29856974740725743986883371311043046,212692057454238801643915383324452229608,277024282334840851536155597181359485313545421141688966694168698686390976273023681466503657,44542568424457712653901311507501547,200727545010123037155373195676716569068,206045106198739534249954757431967027694,23447356888771741744569669006987761,41945152189828673927506035142103538,273045696443562558398912539196184918592741771935310184954644986871245700296923414462239221,24502874186638529578146048844829174,319032975336057515630781027820275503607,3941850149484205748954369036792,2674044785497858175912212894201,24502874109260193320881697697501691,24502874146735860711267074377716220,1644360053834124834132871930343378427253245,904041075565377921909525202536394733545949871776993791]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 58785451458801692817330569490089087496561305892142171223012815371979195610270408913584586441858260784081745787949352265277601408114389248920367290403763060513809407080153795080220702721721955937666138137236096561055591583705989058779035908593741347151056708663867337308877748460152134224862981359835239596476544664276281086573993207579289936822240705827419067690687624870031788183411360876070927757859756167304500435873936829079694483671917580196454244657702465969471950903673983977831785653614425702187833991371958133443524601771579378820817261566037479854950450961442093835094334669319436031814577171719577287939314902169751470417099132555610045447341075716897817703291882170867556197367824172004522797500260805172412924093340969622899482067017087921743236829484997917232814389583804503249985049925366772954298875907627965187493757533576969645355105332979683087641570594324318197967854935339746432585625196685203816064984347589496817238208781138292289596374711263587878034320568712021540668836415186348730573208653822781472165679792805795278469856272185993592657980048414761032363024763117192104345338698019294580746212009283497089259703352155509491744085543786158715015905372300642730574573937675506485789536902098860992691753565709556031174744232155141209702646369302225357576560308854822545538753843231888699544012159647353490887117929652297504055914175216204825717895204231984708732898544793145259837629407906681110452315274985904339866905187276245188007366377887713588838911017166534392323364082523712577303813007232941068160375758917112782434758999166226146876306296720483750307840290879656767050901669375824581495787384924029245777112861088526729261110803467722973234358904918864572305679545043586466690723114716990461386151527483319666070210878518453645756890282104623377543818637951841132783563856143917893373646278389623521166239916341917981343675371001239231939248532887111532010180060469101765036698973930126635027679931315237284447237174742406849674149947983865248180291014074227637237255870043986814975433137220944707102242929269748776517975851296967416895042538485808015835938430394438582974272196905549796960152758526276675122252770611786873414825105981134429180427247271978616810247520142048937963482286826702865875244868898356654651632654924481686256276115810187258600004207240565344553909692031564226860243454863866643801025881922182529702462457478812150227574721527205069012991845364355059201283293205689352834316433675425699022217276433371542904986775406792202191404578560848122285652222523553757275399720282271152099698286196459246841094062555981648243311118421256236090072630418147637500817513927011652543394467679418163522424216119735567855075530124038963733268513162249485954319322265097323695472794991293256579293217404736642156887752125010801308557202331516303938350210044914106755606937374052808722111814386077052983014768997987546325651092875338434066806427844223896718982829019203100650441967014680959769030163291901693096499201762513508547112121042514465753081030495572969705381682422377064009290420560921760207016116346048549080667229503653812912109296065919321724584160830864160936608560318864238489320762638161811917429539727878016061938721604962270202826954754044511758481110685938414650220414607202386769118075004533753288017773373259512507562840568687837812500656385497938336757482766759232854)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [38944454997077333451023074685096452,380176407275923842260080016913644009504578146004177413,271056403497923414480615542076259060157357663352111357699471091947475879552943539451367948,25962752096817538833002882751959567,42837340469862738669863241236419093,43486615319706200879726026239840792,272548373207152774407081688820699522677659031804503400851792483878155358043981139577967133,274537666152791920975703217813286806038060856407692791721554339785727996032031273080099358,138791064099,138791326244,138792374821,138791195174,138791850536,138791981609,138792112682,138793685547,41944676733798531495709248820711980,139867361838,139865788976,42269195287456958222492404841288241,145238495794,145236660787,145236922932,145238233653,145238626870,145238757943,145238889016,145239282233,269067110552284265261669481211010351871938122728931403215121275056100424320823147457974842,269067110552284267911994013083671776796955838748921966829709236039903241564893405949235771,140938351166,42593713841115384949275560861864511,142011306560,142014452289,42918232394773811676058716882440770,42918707850803954107855503203832387,143087342148,143086883397,143085048390,143084786249,143085572682,143086752331,143086948940,143087014477,143087407694,143087538767,43242988661935772078342186262139472,144158790225,144159576659,144160363092,147384472149,147385389654,147386438231,147386045016,147385913945,147384341083,147387093596,148457951837,148459786846,148459655775,275034989389201704967534068188772201953143596538499575824406842778818338284973547964371552,44867086978116139380684467528077921,149531955810,149534315107,150607008358,150605697639,150605435497,279013575280479998104777126173946768673947245744878357563930554593963614261073814968636011,279013575280480000755101658046608193598964961764868921178518515577766431505144073459896940,42269848960903835281478738002481773,42594367514562262008261894023058030,43243404621879115461828206064210543,43567923175537542188611362084786800,127616597381139409817474135336864092785,41945350216704183943947613135671922,43243424431337890851080237217976947,41863963074673623860926996015354484,43162037289307330768059620097659509,8762595218031459531729811590746742,42269611266746657269405941041074807,44542112777886345611356556604084856,45515668438861625791706024665813626,200933827164143497274085072611319733144604170980024030938496413208375057057534644613059196,24649471879512093600982874595137509938400106572568664960531707246622910462583425503869,3288099321908733349558587888254,1898642373194265799733816751506361961281626585579640998072970158074315417924768152132070445695,2931508511770125558515583160960,2931578632419250345192301826689,220665883797424726302504623100560577154,37159692081219339868212979138925187,32291636424574613711617968346075780,3169281252668908119266956415621,3169281252668872081673844429446,2614616409171798506208734876295,2852329916837526664636671988360,4437086614293784211702045217417,4437086614293820249297304687242,3763492480381300689683561190027,3644650234838872628229737812620,4417277155518394959670354580109,4753999269073784576075503768208,4516285764802221305012859179665,4516285765982939033117443494546,4516285765982939033116906623635,3307908780684068547398021354132,4991683760158784831759117456021,4991683760158820860556136419990,2931567749578026538715247284887,2931509719957967308410813944472,3248480404358026903089242706585,3248480404358026903088705835674,41216362200272439403626001102967451,5031297842006212819711761978012,4991675297235325671585865274013,4991683760158820886948710453918,4991683760158820886944415486623,4991683760158820886948711502496,4516285765982812925730270483105,4516285765982939033117445460642,4575694797429831507103957062307,4575714142308998702820923478692,4516266421989107470946063880869,3288099321908733349558586053287,3288099321908679299764377227944,4753999269073820613670764810921,4753999269073820613670763238058,4575714142308998702819847901867,4753999269073820613668615754412,4971874301383395579727426818733,3446574990340905884941785371310,4734189810298395324043813130927,4833208089955706870690890388144,3406956073380423191238183490225,4437086614293820240499064181426,4437086614293820249297305211571,4437086614293820249295157203636,3169281252668908119269104423605,3644650234838908665829293298358,3644650234838908665829292249783,3307908780684086572791647113912,2931567749578026538715785073339,2931567748397308810611199840957,3248461060364195340917863092927,3248480403177309174984658391744,4496476307207549781085215986370,4476666848432160529054062219971,4476666848432160535651939324612,24014927634359034497631122274652869,3644649025913053013600563106502,24015492156778941549673108507726535,26936159182022499016046890506031816,29856974740725743986881171750916809,25962722369331634563314672255537866,24015403004544226530929624579445452,26936278024265237448948147340841677,40891843652658051479112226904380110,40891873368057206489992163032306383,40891873368057206489992155247579856,25962752096817538851015082238055121,68633302731397278633974793174121781152841881474328618690651057824247199088488451267482410053968270034,220665883797433188783241912310643987155,354244615838900883189965544579389297365,29856964820279730287409215859888855,38944771949623418457329287430148824,202425796873372855212848259959336359298476998522086809078099102152417051721143675136545497,265862394982955378107340423002442961626,24015403025096113002293316307948253,2232716273312995527943586311744583991273531242936659929827697089099039299511106018970625676004,91714892801540740355956259979051239932860737852136,4516285767311230720409044390634,37484250257423127868046414793085675,265863855375867962913309200399693517548,38944762012251852933385782236812013,38944762046103104066194100110496494,212690516020836410021178806148493480687,1341079759840499971006083916684386130050996685400183536,27098557110553816461373319267160818,4282233127266247505560042566729314347337978611,2236790345265664484737596657897322037013752139221406229651570036837316931523961283813146137332,13470597561009150779875443102776468853170017013,110356576607101797108096338201424233487612941472503,38944762046103104012139907586724600,25962752094399687139712835882324729,29856974723800044570451414247576318,40891873363221060489695665292317439,68633302743628944726387803585262442368292791163284956240254932246010456278503373768545170498178552577,372204367015233805325378681560091398916,38944762046106646003185838929744645,212686865177187307444816908431369081609,26936109645077081523396694264648458,66696020751470984733766391730077383561898155393595328294097680,29856974723800044084053858399326994,40891873368057206489985562741314323,3288206923538307164594506208020,30994037667177169042873213675049750,41216362206317068501699146976498457,32453915510862602248068972507730714,4516285765982921018718397141794,40891873368057206489992157663499043,60668581112232381681842144953609831217031139583101666813416229,3288099320875715681430851162918,43486476661956663344217073532375847,41216391921715633288841700593537833,101248867491562818833801255342198914292288746921722165474497322,41964343434077515671583358318487119015909215471751606002810431728223851307,253903155390880391863926667978708063023,24014927625896553688260121381278512,751327671079381300143742187551609514912241527158018865,3114405128404368115794575498863585692045426701708126655283,253903155390880393044860577660962050868,180786690887019922300633359198328099638,29856974740725743986881163159966521,40891873368057206490011954241606461,269408099156990343750078204944663368059641247310123838,7171852665026073365665195712529478176565888393052274446602071262171969,8478221264718378673909918299561209575753489472785167079089138405855950394545403906166798184387395,353595011675925481313622101479824364356,4991683760158820886940388954950,2931567749430452586125570872136,29856826164950110498593756398719819,36348613616830967308897256181633869,36348613616830967416983647238525775,18323786508416323503434554088624281169867915767839743370614937055737621963466268784685184877630288,37484250253796350409202527539336017,45191318289781158529746954191278931,41216391921713714629284258033079124,2931567749430542671314674815829,2931530272730134617810258924376,2931567750906282192812317610842,3248480404210543035688134415195,24015403015424558925480083706876765,36348613611995263976402144514282335,22068687851214777970012093631697760,3248480403915305045320213468002,1742442458415276322546730454003616658527079,200727545010089187232423986059018802024,25962128096456232452716146101064554,110356576607101798487359663146360226311469650940780,200727545178486508242608070025156170607,30830520495764334128664042811560816,204715715527663444600999124053932512113,38944762012252443247225932884710258,3248480404358008888690196353908,4437086614293658086717048525689,196739779833637423912041247776539153274,397739251164516792961962877,446096283949101959950209920,1030085803425866628615685378947,11683460271360928952060639893885830,269076216827559675229064073997677231325253097888335130694203992926090775845286426182980487,273045696443562558398912539196184918592744329741608698212350503529065769941989245848949641,4605902978872568999388745123818409539141395641580099773235066494975098491640584195202524846015728875453322122,354245183993966258135752028319805182860,2814898825899734948486219871193763530478477,29856974723800044570495402229896078,26449272401930184010181749831209871,275034989389201704967534068188772201953146154344798089082112359436638407930039379351081873,289791500574969112473386972039515607956,289791500574969112473386983034631885717,135574229910,446104400660633770826765207,343615741612568149783125404800753406873,1742442458415038590909604812374814252602267,180786690877151461277913056608269046687,337644682622696886934710375181049500576,121319087369427989526499044688662689905019254313890,279013575280479998877934491506243544052610763929652856466991483703592934451230787492942756,36348583901434321181318742463746982,29856945013239396941294192498840487,25962752096817538851017280993006505,200727545634048443732645679314963469227,3644650234838908665820970750893,353584951521513355536728045205090014127,36348613544293647100473241506714544,993845963730354090201080174089524756296421469681980337,40891873363221060201438898713957298,25962752096817538850997489246409652,206045106109543777319787973784808133558,3169205089899388377286107468728,29856945013239101721331419108086713,22068687852419423748623281525494715,24014917728420868575359661779751868,271180037132861326126063841157587932094,24016086405474498940258565040116672,24015403015424706445376282910921665,68633302731400262573393257321728896442236413764634692019201952061400250983941329051680299056547271619,29856974723800339790473566635856836,29856964832369726425382651124257734,24014927634359181999515119844037576,25962752021862366931282223063634891,212690516020836410021160769758677701580,24014917718748576448615305640973261,3644650234838872628229469377487,196739779833647096794409754901029819345,289791500624483086086589599843102626771,24014927625896258540359344638301141,29856974723800339790473561267016662,353584951561122601090581810463697343448,25963197680277837977869680838185946,26936278024265237394896148203344862,25962742176372263093350481607529439,3169280052597579692217973642210,29856974740725743986942745207378915,24015403004542750683297541253534693,24014927634358739277657348667315174,24014927634359919941346655232824295,354245183993957794326849152608494523369,180789044280397931634582743388680098795,24502874167286566609022247913329645,24014897915335315691232747059418095,24014917721167018437698118224188400,25962742176372263093370273354126321,212690516010915964745421141548668556275,25962752096817538760938691644265461,180786690887050145888953636101090939895,29856826167368552865974546345759736,36997412994933269685059215350305785,4437082995780556760633517315067,29856826167368552865981135898317820,68633302812889163357442387558376341599739341927769642379984057338612804508351322279869438202226185215]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 126844546349266612618149715957348351563793344286248738003212718413565476068624953491459588008845581514215039486078938921183913231793587147161047140294987207939446668127917565829426905314085093308704263361467968926317463134061885027536955109224041272628026788515287361906313001270893414814073974799958385780507755052810649274976876393034397597787291000714637226800909841731119628188432416133110937816938811602462456027762674561533352991484599682393078805223984470405015128186757659810145809264383664130641225424393769505780665540883647536145877195784360076585389057883134855594952927130970274603920177406764451986188706567060248131457495345737829363266964380022082930926002839361700235403663738545928316260533567138945487095567687028478678335057076421155507564894271965343170629894848684867231709752152863011366618717151308623000374565600465840817529784996484295227404336397865865079934542119409049358240015428111164619234882143116100307449635721961839971856676490875480798178743732552245839637588202088429193780192254515834877234035087998936262266065110783594573664839854713521993542710896624262245937049333092835009593162588470537562793442372236752210834967616074427713846818254158534972906676043337028805306315347010510874021081296369066049249045038858486042796472791407469399402112378514225039358026307621816116061519204621706903912560295269819869907458492148382958146485525534711875688323475124291462173991722093905209230460437306757300582320221048822712278984028690269462492019935847513684896202877374543313362677606789433806805793258350563586416857368565170506649462615591679813771217858083949535654700263431323395937097793223316914898305741762455871960434734037532814127860278745718783528909966524593338124646197941030394774878001960282807768636405152367212288186774129516869576153227462745744136670436922138886646619660319896058952913544397553887418651297995824838014822848404787920545777134971475629698574145209769280711062474393354409955374164122136529369367753423376064648473499964494392793246570666722702204839808462659514567541381062914833756196659845006319308839965708517589522790785836581222936479859040559142942396937237656676681872052487448815637178147420293673446175747736496013080252154651914070065307250677810297208011540568252354896454902987339444061281248732428761288087487472633929396422467312612351857380898867871818174974160285457867681682499647890770462939757662885143779988087849447420411720942948650959168698779505542440306448179568723476449391610991678055910501877164405026295473301705010298297236776942725059018029736133781425849960126505703779017978691796691902481114639547271325890824322382095331642255285638625401503398636796005151487787622918878793997355962509452046108734683133751603892099662431447439888651416916880687304046109626199390733159065623167251851623001189034449564507498765659513917682779533493053725281321352961397419929541886506763373551748882474588262394568901552418314817267385130238497972791360557911802887413055638292316234312510793761554545061721115652274869497991025981989339449447545842280839355309280359427140281197110781528036428511584420529603879611683415693560211170363727741039661665560133494145273055104651860172639516789389479676290967581818276207361933427628901107854890771304760595214097918326562182538965438040199501088583185091693395957239876475578298335559125259380843684936493241687985515254661642975282475820509419828454271265056987952597498360359760085570185663313045324968583963910811881089617884340622680388288486928205831763700720637769017998913808252896525387957235724740687943123855302591000892217738640345469851567787512859365795718940850080796083709035242334793718074564347462893319672514208612974286470276991703780597869731786860685711472902617035257572285766708191942925609706979235852365895231829750462535513514445563623119212630264936491558250723054538691801729088950282482347256148142986158673381442806979635594695199857198202776740178245234283309823775173640709044344665671351746280848000272536640927040061191905974890328007844848045346631904628911238074778589244221014234925341886962032355551856982578206013446401496550238887455982075149949542165622011497069029259016554434799404895951490941177194612554947518487983460512103760685275202413708689132917492962491578839851309039812904862384058402536199605754086842965294031423340636883253091729941478006711494295610299880414382288)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24649471879512093600997685944326499513951374605925038285400553910960478076319567221760,25962742176372263003291684005385217,354245183993957793293813470082250150915,359053624936848659371365383,2703702151933648721566110946313,24015403004542750683273349849846794,162184233775764140360870569237741704204,25152079700950013273931205525050381,4516285765982921018702288819214,196739779833645886687998519554443842577,2931567749135250637747737105427,4991680133381361948492717265942,206045106109574001498440136028421133335,38944762046103104012124512275960856,238233069894877496098360313698568884710727557399486408348400469472527352750116336666186777,36997412994932974555168432090944538,38944762012252443247195142530569244,101248867491560260447672471904780559231466178434030047151920158,24015403025095965428340726094664736,36348613544294975410161736666747938,289791500822568000662839593871653606435,40891873363218994328232227413595174,24014927624687332720740317417149480,8378088712328769401563201067632124131127106950001919361782831901700035136234427806417299375952939,904041075565377933208449875214025093337189220350170157,4753990806593047240681904968751,40891804034950016888066559675470896,40891873368057206489992154441356337,36997413005813749779671864846849075,27748455833809861944499745350947895,25151990531790484444605299572282424,4991680133381109799686920508474,2896650335486922270927977336381814061732923,271180036964461581656322212317681587260,271180767418438420582623331999615292477,29856945013239101721331419107988542,1595459957349382108992000183049648198050710214917854271,271180036964461581655187122689432392768,265862394982954168886372903193915429953,30994037522090575153807239197201475,265862475835275876673440246468148991045,24015403025097441221909818387502151,212690516010915964745421159140854600776,354244615838900884223001227105633670217,10294117755093614797191860435475607220038021416748100520453798546832317043946253591612935851074239881017824334,4753995645838190659735691203663,25962762000337853134059480454009936,4753999269073820598275452965970,2204197769644312720022061287214230860890005132440243599866561386082533694547877082322152232022,1236409098150187447892556105895548744757528360011488061751132756677924041370304313891740297651804653786201,42269383506330724898931301593289824,37484250253795317373506791852446840,28234342320872701009454100571133076,33573947996896652992639685916666307586642379065461458047999016073131789913250380158180,36673023200336669877675822262916325,4098382323839923461011769961160954611263907720757471834361225699646026846523659708,200727545178482882498184913062997464509,29856974740725743986883362989512127,36997581374121425610610668426499520,9913345703617749014679162610683965002797712104316680926368528937684074375403286297873779272029665,9913345703617749014679162610683965002797712146222317552017918403875712737540901963100214670759402,271182714648602611815201425556213863918,3049098175319061122623029178705868187833839,151203619688180177012303226938006079173507449145577036367985890836759443647026949315035191097451615728,22068687892318255800852101250422257,1640357661365126371945084444492566110445353937320285690,104659981610748027369118594368823454774260240234221890430998015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9227420077129181617914582525208038226333620396059752447590791797741439814436834434415801859969687158879777821502780194553007577564220212552993217092614345537674249681174997762196036247763902335859431661015794402837204448486484994332657067845744253559035518799479445396180667037994497294923469331672425579456704449828725463190797038159611919914082942332306005523335733196282345705082510388251123207738187911584938709505622218564911906468959375290484876477512243639080346341174973853911373227759665971441658786372505589830703131278207185936854446214777789194768327180794590169746458525060573040107677365773818390041185416438516034595201832322034717461001085363814347277760199832180558096194232367098257379868585062163143953818632184549308081720542469321139827065650502407546940788690988071267189896175673915877791905571812898859612498370996336450413622732241469607348544856181225344835301367726790058464204864319677904058301506950255974321192439912544006685593291131186345813272612660386052702790887715184872391657192183822704666356044091913452213178201637513001398593472828895774216556428268209192598672923745120544663068791809566527867294857043228223507183380269992099251904220286185349495121436440131051059639703111732703425067242126004306945300710983836946770812298019297067198081950699193272386518097722442911361960177917687975240107708847440146245108641189401828179739484229873904007598873640234928556309007836845937742682986708099440684458384275144024483613266206218537384795545766630862086594572140747095740577628862095020939595241808559938943419158329726993365370181901931416441059947438312277492771532234455815218412132346778656667513616673457384387290544743696250795570294115318577330437716938252225833626434866729297304505543529124433449875604003129002094711143726302748451682197005174963463074167803941363980175423344688715934077521308163680090420932913039163369604535746662344226381581106692473887329908787336245350451180476134760943415150148401109097191172941577799479274619834055610697799691581539301269342503948911692506672175898480072551744818381141075430583878655045073163217571360612621510226653442351035781180141656681657931764734863256410973655614647391922901006158047519702585196842080294158219961842466617229711216839174435417743866865611212563123528271152522602872319247947507148232559643949102038604870698708124524097575293097741356037934735274359761247476077967183899490945929341110189835437611617934912291416879820757264074383779564748908756172381698549764003362527272031833298560729745828098573072076987772456805636744873271796771012468985368473406566187198563277232297895592093395758591497547843891464102178568652414739285752080004287679812991892874646752871952353559500613463357941159467812973817362641693605039128931777659050499657335821984300250693390229753670140466945166709350925318329031458250791302811048967115216107467787645070919923611748462195887484649884385518565171082037299426983502765140429925306632443757430917603933604380905024688547640655922893342708514046462475735435141638377512573523298967547257446146651883134464564961185928869181653219366682847910820689446426528246)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [271180037271499726651875011740520158767,271182714549567408672370972777689912880,927990703253169466154378442547320940739615716728247859,54455112777958980425268,1426203646406363384273394832950,21905774882800077508576728058009143,203386325559850936588295129537867519544,36835133924361464179372770690438713,3169277632975053047279622985277,29856964820279730287409215054583358,29856945013239396941294192498742848,24016086405474351366305971874010689,2931508511770089520916028692035,29856945013239396941346969056876100,29856826167368552865974538828551749,3169280050826692261144004302406,5556111869978225804651614344778,5278660957928441062175480714827,5318272621038750063339484911181,5278658539781617894542712936014,24015403015424558907461287150884431,22068687852418981315028874801878608,4991680133381109799695511459409,2931508511032147689380639905362,265863855375866753692341680591165986391,15577564092362419610404890259658328,180786690887050145741343654714395563609,163706025371154781616953599482190788302644208735836,32886730854124797821054468377034102546341315057246,110356576607101798487359603907814437536325272082015,7405832655301804404521746210157450099587636540951109178978,48552154674371923908195,43829788191502278694500,26773830569670458164952863059580519,8762981469831269181649889574098536,29856964820279729801011659206334057,4753995642296199598409037420138,1210125207961151002768452359284720778028020912190909491566073123039778862749901573573304227448,38944762041267400859782167568881276,3169280043742926342063968491136,24989711405600417246976269611570819,29856964820279729837049257687160453,26936159182022499160181877307217546,25962128096456084878763556424652427,26611551472500956498200064340235918,28291976052435556613178916038722001957210034579899247219956797118167444470568878118543,5278756467495661392751661061777,271180036964461581656322210144965105299,180786690887057399443330880924664698516,81323424927687809251506531637354539970451868174459728516733175231865471909851093904880216974398657302885730883223,40891873368057206489985558176896664,37159692092101738279995128829875866,8378088713822014179947405538771171563651319106551619003654326693648378077953877577258072714548893,1022715908481019189318872975270350427099894583277984633960704293966780912326655224668545652382,36673023200336669751432079271696031,38944732330706458010655569989899936,2177945402042579981707936028535229224818338,36997413005813306931700094663300771,1481004571746467187767210688394810408146603,4516285767311230720409042425516,1595471651057511637145781069908116348316134054427727534,24015403004543193477223899436586672,265862475865002155865607708504244786865,37484250257423127850018807111456434,4516285765835365080527230211783,29856974723800044570458016686970568,913926866160915568091974951701522258142040464014736872340085706349711552342810840022964480622505270974155,1595404420867097256681728889255074673556724579534214863,36673023200336669805618211311752912,89397958353,14674832311350566073012578913120812144191968983,1644360053834124854685791491456983064057561,212690516010915964745403122748622673626,3169280052597579674625787303644,1041739373099355179333773507664016218214481359213565664,36348613582981044431769426878961377,2373964665282911193225364101751031268513510,38944762012252443301271327436412647,196739779833645886687998519554444138216,119640824322797747452775220116616287977,1210124213193098340356628711467246247708959473981812879033858097273450456203425795327534405354,289791906470760073696248072816679327467,2297891170954439507351533885170,44715231907040337172211,273045696443562559172069904528481693971405290120084683857705915980875020487080386986546933,25151990502771689855203334876337916,225985959905795665316196373801070106366,13470701009512262547749974572482635656319932159,61329749824369205748981400115589091799416024823420034396472444611883318925306839041817831201503979593394641704708,45600675622578395649800,36997254528935653899748888864331529,10005052861550620673851029824634961172715418922297705404170,36348544258338844324355649970378507,38944762041267400769710189517477644,4991680133381109779898933352205,244588255926579839505733129961919256335,289791500822561956476607513468725761808,232140616978426982589830929,3179183572912907672899575453462,25962742176372263093368073793869591,29938094473203659080596152629401371,47371563053654512604969,2941594590952405942802891413292,36348544258338844324349047531411251,904041075565377921905630841241999991822377204750489398,2248360270018290800717692245817,1372155428026574984670759829056348108658491,42593733671128260689424696788293437,33103031852386599208192030580414271,36348613544294532688310568200705861,388071239078751689385285452,227315350279702071877889293716518901581,2177945404152109054947954840167721465911120,253903155390880391863800549596955645777,200723731917054684432660171225414702930,2416733410593332912086616512346,446099678294150901181552475,3169277632975053034082530236252,1486468365370321746775119793369729260951389,29856964834787578064611905178605406,11195665625187754118371030811754408379378931552,3248491284247627533779473307489,36348613582981044467807019185248099,29856974723800044444341828588967780,16714508171728172569941815892154213,4991675295168948019971099367270,4753999269073694484289868011367,4753999269073784573876213421928,8378088713324569385916912485382235271571459620047735182103686033404680627848818222282097904883561,168167545084268393155125295984755382122,117294962603305992483205987340398834979784388548459,153389335164121040087403023316961581032144810291701134596924186427544968857198251758202813365680084844,110356576607101797107680383093341082296983585298286,106865794048233695948780820208650377383314146775401430406764399,957920064176400335405481564922562188691585974896367472,435152681107314611667043024422164897871882117050465996686734748118242842417009,370019630911324251741284345354777949704417750676043179414539857113791706994546,5278679097571677947133996210035,134831242885694185532614019599237824513960719783796,4327505888235955207053672222297310950762282865736375663302050041665397,980554908393378670689491457918,194748884720298308927348689736665649560902680287104,26043871814793216247707131812812674,26936109643867417779956117622101892,8762912169371864912962428359251846,4516285765835365080511121889159,11182081278511535355100541697078428811820524414494350808970,26937228869813939141776928106125195,8032388858218151860399957738624910,36541956938209240966662420811063165305217582471055,1069699889406013868998261839762,180781498580257865092398186884493481875,167493032161151198563029287062559299476,68633302731400760321699651307914005923260348811579823181154047344711197529632259621649252249525557142,36348613582981044413735236354480024,69453588600572958400412179182647631596008321742459306663872423864779519789857954906963997678762235801,4753995642296361760984998614938,1365027924599411942807367701611808677928285513337018268,36429148956981105958248067685848990,4040897443360881755720910542752,3288099321908715335158465959842,3288235946022119232128468522916,26936109663210968817620531005495205,546329209269126762632302446688593689638892361587204096438724302762,58862568382540988876558534470532245223172496224691179100511668455151343532,750430433181945815379398576720712732711729806218020373497479960494,10073941887958567932076724731337951918703201170631460462704183377434112428567293076970203092532964144068433843,121319087369427323371008308165183199401885728610230,25152634298079349000968135009572793,12358972013249248286339006447249670580376738556513280628668,3307908780684068553995091122109,204715715527662235232439632857025091518,354246563187936337726579457820912326591,566724053073736243852545113634333164694004329253417178318839494140327881191953286735694785650585790355392,38944732330706457938608985564256196,38944762046103104012137697557387207,271179793743935201531046476143653558216,4753999269073784576075235334089,24015403004543045903271312713062346,1607513326817116816081049305043037523398722384944011211,3387302585072822131430645241806,36348613582981044305651044321105871,25513157709174282682218376104739414928141933905928956340705237,676059213279531434954200402128892470326687973922452657641831137523546424744870185249564662663045023987080841814906842,4575714142751846661379248822235,36348613544294680118145767288313820,22068687851214777970012095779477470,562244015975655395433196426247364445695971147653820773099983702989000251912818647272488286027289730521055,3248480404210452950499029424097,4991683760158820860556136323043,41982128050968765136304919934385828815255072633109376002640052571998804544767694956532151667438571502126162639318546291922922,167499604147192101635728553459038296044,244588337076025294740530558983204149229,29856974740725743986936147869997038,3308016377443467717804030367727,22068687848796336359231651895089136,180786691213871154472293705198686738417,29856964820279729855037263354238962,37484250257424161011815332364720115,1372114218145612650425752154455549351991287,4991683760158568623783234213880,1629787942839045354120790119747855000138757538923259926061611533989750073700774753797778970623]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1801609142548981529737980366860779851814113890040500461255874764486390355606264317134483519286821744429115862384209953081073762546049065455298382287620859017821636334099726223342902042172645327230980547703744255927263954575788956195794276904412202856504004689607847569490800140468180083227197381801192787352212993815768519418368611639217640302613457712182120494619194421000148778766013604603282602568926011212155616928602394503218040336342800681147958309642503413468141117401205099625621768650609578938212383532655826460107683958886144877372810186150653562106046831285443800487332863834895231373261762816802450852179374500823654820198105359865610696432999342096504367066775062517121786891700954134524864605845865321094095746915718748752607656146857694972480432010177111446029753248177292562148534584464001564694740639734925804016594417613929997675788734425558283130114227022635689253200041406138277367066160455471709351892467478901042287473192834690300984524107721228250710315960752310431220667965858281504279057539109545613393387463261875868764465057466530055776803634562590919143902476853665209024651574787314229175883833973010525000800038538953520038884036700415437377733879779089301552277334997357820253009948437184248442949905543887211641895176684139396721053814473541671684017025832020543606131784303772759490304325723835784811774339619455839895409479315640282979625094516361745923253847377942324033835601822953563689845326770222707298960431686124824037292316106427430291126662211671427671598472868585614507545709155836901893408371994720342730320401732713622306546141389212956999424156976320715059384590942536217249456783930940866818789343337325188525753966217204818790215005185048985046066058171781150867443145587212098431396988182236975142425395168662898251075938892625181912249311876046486272517036446755639490002229414583616307054508667496339961497486171316026145654193610832100843505886206928794999589375211901270184501009588330385513910571209774685094708718788304247147467630951757172500176393019316197228398704536383589029200181218153690563295735798276789427509248840736889294390982003068654154827431730387356683804838536400955537971057552786099253408620513920461218604689359711761973765810028550808004558272034569118178415894822258867287555968553300823734971374778488099059069068278983398812091831023611345605742844943659807256375332263519956604266738436379614947871955506478024422753432845152760977152088550489777900816034099998943686328903155669971268138338247660222609787460305233984698592344713199173588443059589222121816322160308381881701947373893457684892357623769624012594107245560457434805475672053271453665711385054398009436470249609024144139653643418581533302056122129467908390953986946108329786300595105160630068401209676464895568938324525618105733457713642591637494029402246935232602256097010698597803022772869526727951361062374178436093834015470360103640762288412993254780904471875844682516938856202661810489840204975258172619045672373272921040513458435189627500972099529633227751680650294478646810484604394892134227396636226165591121300271928895595135653161429910027830563138135775234143805556101224191819272861723858005865861229907590315884667101240512181654001629489495315224919991370170470760906938965230466518019739031058049820949083506665308661522834393219689989664425874507103200330110582480363094407976994913783178872450418348634382718493891935416501117485482540200180992316841601527050990910158965803885270288534959226696702722686462984671142568972012448823481157820433500452114679333476714220446513458122899644761948642092488508236773810971165996530124166969882773536753896813232987041859171122392425105627108155232653598950370555333602257368946791376034886975429076933133775324412064194533277159156806991337031318899180521071910717108991163287494264322494294636814682153858854951635667822907046169361409592838764438366223103240583725812082708126941910705304378313560093)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24015016766041863045010915011598351,112543654968936352920353586962009383450412436822033,2896559281503001531221625884028547244300306,13070103765463135331502226614322835946057890073998031689748,2269382920887016272973400154910265408550355479546054191903158652429428497493625034784994793585,36348613611995264102502930590767218,289791906777793382988576456890967005299,289791501060241607873256039778228803701,29856974740725743986936147870128251,29856826167368552865981135899105404,200727545634010967032489831789606672510,121319354978374359577964099074269142554329829447808,562244015975630954483228734510415280188948501504073169481809731823199749924044061914520228409082614421647,1677031148742571843706129654745170036005018,227993396456178605792060553059248274514195467136235507274992206448331679963371,1644328811864511974872352122678598003038444,33207904660844987029742,26936258217225494326579274665302256,343615579333458902830439810956124035313,2971915266736062378207733012821894216748561740263029797406841749627321200281950451,25962742176372262967249692041451765,36348613544294680118145767019419894,134831242885694185532614019599237824513959914477815,125703770752719159187607211191646153839816340674821,252563705030939839641123597313348868360,13248009306328864790355092545181346770279766288,4516266421989107470929956739345,29856826164950110480574959574227218,40891873368057206435948964282636684,1210124213193098340355413882760831622342039678211247470380565288118973868382912269662241790350,9913337554477861604191550527576732647413749374762415488107675665891208946879287367930266913970619,24544255139572223956785245095058289510358583417795713361418531964274240065392557760445590709324559380197033938003604680055295]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 47467988829856188563394462113559345761558723921175632266595017840152440618668063954326988336089627251754450346263939486084181981842169465178191936940372756214082973883140319789747648496496605727656847759446501865711155480405089959577196654061584661210604336209572866484267791634878053763569371072513520233042065891419582151819582761091327366549376459450199320281553558857022678614821309044222591168955645671089914175408011633801648576436988959701255023608655080104115825614521554359425422027060780740226736803530344138113980460588918213939370786191164231389012580073909571459756847486133442085541634083229951427244064125458533125411200114204737985789386537344396652063477367221668218246703155317075272606348663505471567644801954165191705338288454774005056651598686531798775895769188452042140366182236356070478240394811942739238890134749862476550482272242312688172689549926057509965790543145949831541745349559534240616788398080303388329758565285482470056476934682947841815685424390442688315125060456226940205804085350466167967064628162902474230742398826192674830601764035708720500919464942346918962858566246137627153593413250843303902088283233126758033479009136906938435320185603016316701802324653001252653072747240895741884520125688083836211961690763914830916080053457511117959924315808523850970488591003431963817204956791398836653925748057878907094212337089915438360786252995322463669595730662976198785010787091079379168648590320716885888764308328919593890181625288237418137559177315728132835380512842930971311959607660046500450839278855930351503847025815253636727094258853355485900942654689619872919196738842202968214700430689197912595247858029260365478281299644528933111197398166201943932889268465886427795617344125448122649066122536266277065459619245540172138864464614369392969512981674863479061902142221132110476551765036089545102326146246552010774171971892389604043151265642922481317170117190456829380870489702984349418843865130238376796371953903992453315027290012155751436308747603081141877388232608582429700298102531114773812669447796153003629916875169159207848540390752699263448402750754237523117532677243245469119724713219780762705842627509088119386449601574456719590573071255870780893753740133860072743283275820589382037021732776763114571477622742383639330939581317885128304106117434768821682100549327476041447954583071865785170800055064887699744680200312886914522184904316093869937324838250896644911821685600742988326324415694906640310394295135825719903830051325409777366386328125740132641249297946060868920694105416736422152622396943326568294368008611997462751134158042105955152554321426943857576923345126380241919988805483714674315380818484657984378434897762374259040190935765500735327369073391984110773498387664989210957141205031177454593922510789785495691590173081019901326893090877084892128486805326069788207001547971964465171634934149450895163403162681699661189916130034785511670633046844274183107845749824820927834230376)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10000865736255532791515185556012410198269365440586323156012396263469522794793537556850553583110366984360204827,180786690887019920381739585985157634588,3268310416200443119517873314352,5516518345920857878089835911732,10348721929557946407712505632402277769360349753,84329412649726892418595727153346800385933538011044821408423013233601445231931577151311580765696457191799040514622,26936109663210968799601725859732032,289791906470745565996116862691509180995,4991675297235325671588281195077,38944732330706457884552581400271431,562244016042433502840725302863873618088311540326903311912195695941062498972878714948526600695347635395144,562244016042433502840725302863873618088311540326903296938379733992441504488676906535185115520248737536585,562244016042433502840725302863873618088311540326903311912195695941062498972878714948821910749907467213386,68633302739554870952236975447250197520545842325061439442406701164680399682199942376954817707845458507,562244016042433502840725302863873618088311540326903311912195695897505691230701804630030244636288857774668,68633302739554870952236975447250197520545842325061437614548307376776505076150147952136609448054594125,8378088713324569208036740166900658877019756143195976271307165763052906048016334879994062328404558,8378088713324569208036740166900658877019756143195976271307177726104868112259191014273000698649168,716786950799636902249333766757349419196448751265684470196753245000101140363490437811665652489036683647571,68633302739554870952236975447250197520545842325061439442406701170662574720151257433041916475262212692,8378088713324569208036740166900658877019756143195976271307177726267186812628732263163368101222997,68633302739554870952236975447250197520545842325061439442406701170662412460874428219678524897251924566,562244016042433502840725302863873618088311540326903296938379734030553129583822012023903104618255463062104,5541654900248055205554584069194503103118874022345225733437918689815268035077171910861728429003557873488337497,562244016042433502840725302863873618088311540326903311912195695935617981102143699533112606976439344011866,562244016042433502840725302863873618088311540326903296938379689385505260004151556493912255956443514116699,68633302739554870952236975447250197520545842325061437614548301930929406345349815337037481377792105052,716786950799636902249333766757349419196447104957412912607438919009584061352371653779313929855175980325469,562244016042433502840725302863873618088311540326903311912195695990068476721476993351039469448323211041374,68633302739554870952236975447250197520545842325061439442406701164015785684307482817153406893977344607,562244016042433502840725302863873618088311540326903296938379600187970313304938057319547278027975594973792,68633302739554870952236975447250197520545842325061437614548301930929406345349815336911378386518121057,562244016042433502840725302863873618088311540326903296938379733992441504488676906533856913918143825549922,562244016042433502840725302863873618088311540326903296938379689390951107427430621044568729392163001047651,68633302739554870952236975447250197520545842325061439442406701162686557688522566944249599836381354596,562244016042433502840725302863873618088311540326903311912195696033623955073359224216119657241501986036326,68633302739554870952236975447250197520545842325061437614548307371459430794113528032726145581902305895,5541654900248055205554584069194503103118874022345225733437918689592140789076552498553962285103906333319600744,45397236942832068243903152694841369420749815991052089208323429905138817382232724851579106906247817547110596844137,68633302739554870952236975447250197520545842325061439442406701164015785684307482817153406896661699178,371894165035680303054054626876140498294782492598698714794585537782897191727597983458802685954230190124411600370768492,5376634038402276965316148785283303980613704774965981386603799768156988496043024678228619035587831484138711901434233854573,68633302739554870952236975447250197520545842325061437614548356377437341691288886678080079622677043822,68633302739554870952236975447250197520545842325061439442406701164680399682199942081806912528492632687,244588255926579839505282778795813018224,121319354994709242418164930236384027518114983942770,1860309398155730624281987306737134026198033208177579303441198841136483602014509683,5871918700950625503226542217276206442057294683811126580080139624526512630598709737210431980065413643290909301,29856974740725743986936139547646582,5376634038402276965316148785283303980613704774965981386612031710292965388146346343422517805080752279922187517943334673016,1860309398156108103027436791403204376128511864383422343048775184357135772924615289,36348544258338844324355649970150010,22897139079034892389333953781070020352198688937305920994971603734082452446179487409348576646061827918146782950790247732075502284170173056,29856974723800044120091452316818050,21905774882800077508576728863316611,1904775372324956339286461192173596035537895907694101740221296218796698780536248964,4753990806593047253876044765831,38944732330706458010653372845955721,212686865177187307444816906229660818058,36348613582981044359694239849683596,221990000487332983556787324546388695694,29856964834787578064609714208512655,1595382863628683746732840535666752228087485845148375715,264596119242419850342838708078596037902292012449537357477057122693724136098698837843647145,38944762046103104066183100967590682,289791906470760074139114065559625014059,8478221264718500142582395318744064823026429687415789413106676998472434726218674069303561426148143,38182514128550852567826667803088523581459050792059475888246594729744760699710042420381489389005013172633573890901,21696115886713367581569410883856090192613504910596813965335386,980516218044207988565208046427,4660953672000156857809119486945519358907079479437251122858887537460218680432822218540365090655185867274034045,568964071289081647681777281121279218616586850517242568708360295100123019625845182855989307782761317243793,4446917597287732660918953352082,8378088713324569208036740166900658877019756143195976271307177726348257027503011059344971061631892,66263461243426828852118,607236782049738870579361030067394940360754485648823224289259002791,607236781166994497352980530350797462562675880073341880573775420338,28234342320872701009443107065666483,7185011751109536614300512050017637552139443036587885620012787420994484,454392566466302389269160507822584135213407202513346741365667004897465504949870263805488827905436203456878210092997560,1904775372324956339286461192173596035537895907694101740221296218796698780536249273,2069753395206377460509419772870130845664371442507054455131707595860923802328498401818374675386,4446855936462437481309919484859,1193906715405786804095941350267217943638626373680133226845664858496163552218292661490430886754195112827841,36835302284205626273263096877390787,80121723392853651649326125173995425447945182428125898600551815845257305811556964869505554180631841622926452431815,5084117238639342385668598464744172008620086439698519436885064091862080626102304656496701324938129678060551203969885641673,30598895361954162024544275504563085346304052940420977345238476029837407594062333189066,4660951431707867745096028784556704538752325536140474719989795420099837256932115341049019210451636713456507854,3308045404797508479761575779279,25962128096456822784548699386715090,1829383149998767281052188698297951164062682641604738377277693624602484267134926288234295860184,1029765290006275352064878274081965292255848034013027289,1860309400364720802882909360448995905498846643889716188642016853138907118849596378,27259933203440969368532329598354360932160482562030860514077260826468795332481412864994,23775039039284600272171848396552009988085750758,562244016042433502840725302863873618088311540326903311912195695941067151270863962152753436295174442556391,562244016042433502840725302863873618088311540326903311912195695941067151270863962152753436314965651856360,10073959805916505354513393130294656996024428277529387472040585020093644161988918430588916574676766362040015849,362782625333991989527311158791734955463588376634440644162073758113297136393194,8478221264718500142582395318744064823026429687415789413106676998797250387904971474613681170521067,1069691426925276478632840240108,60127351070441838501715812237542240284567804191087670290443320766130130595706806359464470889489740285160135433197,40888090232358596698845174257693335677094634136932172382012785707500691019288805943874022806225317799472822066158,4991221952192211511089498810753581015270341081168478073976170130310142946690528069320559424588051486777383919,609280023460963319224792335297067995028117807759823983639669205360122875146280960522312444842014440266736,609280023460963319224792335297067995028117807759823983639669205360124206808185709754045809638967047461873,609280023460963319224792335297067995028117807759823983639669205360124206808185709754045899730753488526322,609280023460963319224792335297067995028117807759823983639669205360124206808185709754045809654362894605299,4991221952192211511089498810753581015270341081168478073976170130310126610479920226007822017079936462260116468,5159836853800137316764074810357,29856964834787578064662482176482294,334955235183481624156939667519023805866759242849748356153448740515845660830019344139639333320316302920683120071121911,492563259969059541006055933849946214632731639690427670362150274560825553295977829587172293844739490872640784870513656,334955235183481624156939667519023805866759242849748356153448740515845660830019344139639333314270345584979073071946745,334955235183481624156939667519023805866759242849748356153448740515845660830019344139639333320316302920687519191374842,40888090232358596698845174257693335677094634136932172382012785707500691030197780267579729165949734430832918109179,492563259969059541006055827921091323599444246121282110825789047653355750655702981017416583929001689054474247107353596,60127351070441838501715811740219018707929270642029152920799157784270752568328816556506538980145362022849379933181,492563259969059541006055929785323767720795853787295680679077369149123109363245592064758961422229294219668931932691454,40888090232358596698845174257693335677094634136932172382012785707500646417799073658924533984266128399649975933951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13235925210709071879758281072050794154424197797653043544507552055567660815537076542539857530776707659074767749738804268851563338976570151780780267560112035433364530242940577747504453500112872305076545405993996689269444695126959797969603322275444264450406715078816949195666207765288907232502615652984208657891172409197038119776129461090168004462764718904057202416379712063737926035434636232826341534231529771987870294896208550105561014907900755612305175296584683859388537592239048584283626197420493174457065572998253628377925108193044413326701428826516585067279884889636360314009342156600748699965573578257424393745018134071259466789285027969141812799656410171944982829697206544911133575345767191837407919623953993500893154377214279188847977443896055580394243893670036912981688544824672516940421177226640219433062943439970966164193010643281730004413932299919340938101161891304428275623882771313864808553459071106243364044596528924682326826532143037787796211146636039777619995264924041011161767027048438464710916593171386860274856571527839926768424869784287943859500627936632616905130558636092703940107118276151497991117690305322757048730393569832633982590305364173918662320582172813931739131612325208203291196347834024890112835195765744292835237753827036654427286401259371801359563658808296531571350324710625633665098691047088673931207811724916459651398952033055089877199960273016523389149229959395139528867379483342184678672911498373866280835598783178395854552068913587908396475616702810822235369563215554990888979643125545219843443037820274844439341423676614054852297835297243944688703910106922753877883953600901954308273285491499128580293844139006309508292092016299712580555951756365809357676098894284562080283498509614109426429859893025173420170948118561732886141047519677209647684388026750355953980966350340234158215024339849731328030445761331148228029570994367908326494048183959564326606332358247103458853290319257201131981174557212113908611117740699176747464955405343110379931152408822439994309181333788279359097172746917078831250917538977053062111154674307694570441295089168534458812545898410370433628962721813492374921814421067084055128348577494223069721274405550519713970075529721848649461176895958311576759753533699509189707072029263315114751996033782862351623630612726684371963497002464689194466736113002153111218026839519288078412966019668205822178102742431417250366213409280307224678047148927078457610284894050446432581960361574732067392076498972272386713394162454477017051005964104879477085479923196277932453657980860077330090209767557247282906213050809044156331424181416090249407481082880018315913918779894026249374180104884314226884085792639407943328621334072475150500015419955924710958230290983980016652665473338811445312987199377308360359918062321792557742007804156383091226963262814886370374182182174341732199909431672609437467982493388377563840568671721862416710625076315760869135070791342993572129469885506107327264862710554615693390282340291785474239233400283769380416678090358720349566367049393369286856137675842590680871494648006615783338434120222514457749653868795244462134218789812088054752255709953137817438469795066076695247354250573789993319167734716406673593790638683729241573367719679268743138985913593413112970898644996794738383739153874471577064203181)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4753995645838190659735422770177,609280023460963319224792335297067995028117807759823983639669205360122876606634263862892725497834552531970,29856964820279729855037263085739011,334955235183481624156939667519023805866759242849748356153448740515845660830019344139639333320316302920683119802686468,36348613544294680100126970463427589,334955235183481624156939667519023805866759242849748356153448740515845660830019344139639333314271378674709193965018118,25962742176372263093368073793346567,4753995642296253656997729049608,5659071313057130615134903126915170424354463402021289546279409213087306856122222896247295424972479859540896547591426251785,37023169332942664421262979174341686341215660506029862822114005362739630446912179517553784616727791978470656220336150202653706,45397236942832068243903152694841369420749815991052089208323429905138817349559635938889087753464358080758161710091,4460688102808745235149595802857950492928089100,68633302731403246512841360625898980187496477985085543591306571701002281847411714927482327230101888013,656327397265902949867693943516028317946008883662839524731909151386351134726264653825077355509217866695601756026543121,80118145535012706937511058146462421382378035433896747502307374095974665973325456150504226296436586983816219958290,656327397265902949867693943516028317946008883662839524732914027135371751438068691187886379820210263305381195737570323,204452714701770815012043952357322151358986892750693509913045293953143233600224383556106246838200321889323033361837967403691121684,66690577303360200516638482261790904947753847081882024176360470,69453588600573953168235096513854806118227355938374561007844189489615481522239775731912846140449594391,154207973622649109478481197839203605528,64484862807928848371709469293017838679242552132634214194584601,10073608165444436512514477455528090487748510840369155147339249209075201833382366451207671435406144500449713178,41216391921714895419078755432700956,20027446818140112539342505393894271452183960915,122767925149711262755549279844172006143880867412791448263600161016443999219956758858152363258187717984,2444809845938492073119463148127756386147686,2106518512902661197094430959481713840952467540596942014022620664540719499556874904569576004977,8238809272652980078103648508798924982548550825591843969753515786734562355151863837181412223935950645786418572,1005714842826434664493459700483457074330672068657827213319536308296629068612072046290109541419932436241837,13911975026944153483538196384864883913935538059130853066254323150912669064644220777484943976456747623716126479339337002109615152038549728734004485631]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3404702771818157161985609942956888227073711863993414244697974004180850705427759951945349064087899784314541394995255549246065593447819465915176099750719505344282432385554794438686241070509566011286990907692969073274534833457715327965241328165128050427426305627924693403534250877664908027024073282289334767668078980134625830941859192138850971387521366150444434209031291697430105455290858972968334518382087530804951042969882074795148377526556205648739156703611628662809947528577599327826949480863912665718311444212130556014277059887721530545270499013538434479283701833875043251692927781068355185624316898506317081060178608802418091363271296308526223363537304423784789689358566696938247719563098094963260772915354593269181544525226207953018177780680598442291943221535792252009700381872676053235057866846325786748426100309499210942321502866286087498468534904125520671072760438276773451899765178602780504731963706774492255666430532511885611987434192531748148914797694864183367232160946134530742669467159311454380850518464442599657633411923854327958536586457618864021521284457330885682344406143304613848710791930654522738152552057696873251892661285084446957778661880725925255724527843522472967847218692344352218958771607068895605984260978409392655096649517987665898992697266714212184959971717333344977288265058598315584091490042316684350941846357431122097675588815589723824984089118051715825993654878031762032408578921519348047619610640117659794348419286003571295807575487976755841418209101342366227639379592366687662413315809156351109917692076530918081993692062852961716563561526656074690495906805354678381285892633317449530403783138906242807222242141089322891273874207458853179726089406165946572819290472239214605093943909417695857197396975981405565714338512417870147230686757287276327466991709353586554446879240348248203664391892411880068061681940878089057325820549077752638567262893736018617682499854170942212128533280933288194875184096254186539351745242860052855224509803566662595127312262714084167801086534258891982179173244326080717160371982451648024927998819241859900784265422878602088496989243459318996050229235251825999323629823586048232541884913621862915339149814447127034265880474558334143372202796143282264097305634134990685679312013783598249612554211856694144526097042204530657274867009565391280976138555169967233113406731194446373815893069800029065386356596458842876946853329210224786673530125717039315218838509080123849282917376732699057951520788676350540605707914866685793182470655516347767416881604521976915528276808136811361907934772156837650991209545842827318104314125651214209931108399337600576673369198855953205842270928596199087223424010608445501276469448596341816681465142807534077516968603332229360605178796932266249788631075589340945456692123997116117827238975863747955071107308269614244163881686784263023258079302354127106684043538633643138856478269828074698128674305919412865795034831522985307326)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36997412994932236667391085199466046,14986318988001863129339511699728028093735457447850518586865254030327636592097511260327881480445710,67492380610020579504377223389073616035566053270787892182158062371451910868435946075672675932239493688090903551823,14986318988001863129339513135291268226172725234279737940486548140158302803537914734132920030699360,562244016042433502840725302863873618088311540326903311912195696033624620336414035867979277017204949884769,43162235423795835588514793758564195,16415096327181045538891184243112401445347303312,122767925149711262755549269892295243195267049366155352033804674787191624973838783514981610009426763665,37104328633500533613858314290948330916682085394343199248380342383390801532966062501671388597808551844728913889393465511485348,1005714842826434666980197536480353151198084001426679881754953436223029655882537394003169388216265901973461,204326041655190227559447699488857496759825590366991629893310945331485598033365362223062864033418928641947690841944170474214307945583122423807]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10547299558035157592459520295587344426095834079070669848323016165062116692199697011184503595934844434527483913432759620253783694494938289227557323041739551294767993127502791971056311440519585818517088790225335381828716963345761260614428651444593608414746153599446675338409448050899598973198850232749011855455510624515964561779124879637616016470948559782494397104465245286731513177299045719681807710260760890154385260690567372099500603456260010921250437426636587339756352982378196606062451240503779417467032777944589629659668638637879508998566460760141841216768152113550626473134629280191995864260714042168683559418076268553887064865893179320532733356682454051605688286083425930694847441975155523033433890123565950118636319784681429211994145657134705950590453610666375767627433986380631612867838316480095053765306370723853198672051150286923994437834168133916037396604278573643571410446462292376372637964306408037270289442787080783053161903560214519954020699016900768882327638816651101984555825192117548157133441844746936988372752250876834061463452093377622385971805576804720825996062136875322334416428311213180097406202627322147810760565030403299956162666660559440169005634187197474838722128990375082978386440755259232247211624940857137133075068842834816791538186614999578416626724735702985276790480250529087409200908742647893639532789339603189731064695197759277656698270647950013515657389865751725483194872045622747814107158398461056785517962522375163033189615024885970582719542893963227605592947122549128949806440815343892288950686408649653849871791301916467008975394213396549945159248926100381044893954149416793703909624032458297143666907297245922949166431498733544160305117369605055990008319734211336776201103186062406821879607359951595376653931969836128694632493200334399266073729080086990046445425131330765036785932064384467433368898011930867062890227892849294691400436483033841802934845740400972244715593790204696462804528759755158136516493932478397518681684749906554591753214318460691309768229816663210062646134129717673622016588239389025152685213407930190092263768625510482525304451627922946345079303843203563429051423998502651251294301967241543140047931941166749113101597308447622501967099181144172279253228663148837460171494459014585919572424434800756704110052312852861005369768181774368186606854445477739510972051029943709143288013582994355157380619875049271098774627939436273046253989550878262924977359348315736005885629176399373582608346022531671154368905844436501076090437797610390769325851227506012236860087378256042124914827326918030610564106852445679535155163560522478826376813855443042334314386677543939644066209594225744342534911444594298544022992264064322401627330767164682720753510732057693662024400927804852380464967074027378219881597188)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [100895417901881143511824247621119029541737966429636839419551775897657554522797433132843940635908087872,1829384642090071182780701963488686728406951567026307464149663966703258687010826548087827308859,204715715824816203021845010916611596606,719026695541814706459891209037917863474568750856627287460863510246391851798855158350001581872348347343180,993848156205877434220896236076470518277372061660848461,26043505326505768456881824881746255,40888090232358596698845174257693335677094634136932172382012785707500646417799073658924533983528096485122896929106,18324071694449113939385051040048235872561088751365252433961290020337991412052296505031101139132758,5890266689878546075319428845280420318119951900698804464240044420970808368286020089326673687965505847721828697,5890266689878546075319429209538264587639042381288460618117023254588334686830882885414839355153728416811950446,719027515827675725542107251623146735212585474619837889646644426831299606038035686211486489531302304391633,719027515827675725542107251623146735212585474619519118600060961254540917736330494394705847224968383930834,11770526647706934296315399770155766975106548925966199464433,27199224800558362723485228342639031075040838546764792641625609784309002849892016693746,222820299169218953185936226263447783821739012313835685689694327267303574646108316097421811,222820299169218953185936226263447783827726419146571062219845273105734007106883757742858740,551676339869294646309608068003833184804621775196220871757859763473864178577562855200582318773090495361809776900153855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 455680265022044931620806197991555210238749025213083842589195565748387862796327678665057303650224604087975820574321361510928983268921867097723652788787223675525775537414440048292162069214356796721181394309756741499886260002246627949618010110115900384037502578152860441728665394759333319166741203432315389127577770441832851274907239869556185411358768450448138801922024356613833547727224448680171262503902600496122375860826635608461295629482121160237667237978883574928393732402280392862844356734626939532774154233561766737272924180239059706609181784058338274710374317956536224598384655579425937083202722022191741205740989498500463361349141406931372479528690802036814525775952458075565207107753729026527943976184411307309254030890388821767866561003310722734232470170765858395453651262624116957624696604967389943323886037350391181292184908736402386516746484397586502952436107610355091276982374268899553990655151006517885045291548593563480192496974993574138687937066354714714681680593569578593138383726272810132549299517190172809981108576571488792671841964694571227614239473126427948820709200489865897366054930576376520706846430535279400292413216590591028661425660952248945854058193472461668404403816118433494396778598745549258232038641560579572838691201057694323299454944165621196930770151169848384986653230439642282401268434092039942713806944948631828169979678457018612408032625942022510066347571069673355876877056888457532178780653310394411335315089057594241714501195711862370159669292854816810980866672416456628855083583135404989482450836444802138822530991097988160201992757494884849340173194035512648974094337129864370291473314484913639374566525154585628796025193035228700667387102975660483202038013871360963236596763131010896141393374456598065260726026743202762904781968711462019171830728560846525207284767226921534118763630242757075698950901477326565311601498677095854088480002650420141767124747299867245935455700482530013052809942383773007926540189074173908300005515850333621249180960621703281012789737317457436316070984877283762628172161747644370413205358662087758162748076542875165089758264948140594426216211352195175298439446365556208708867262006726619584818677566062984209001992372247769366715197993873486141893735566188058995513559958495816442653146871025317500661505033586791873454940422730126799363684875178167829630952088540503169682731858098097292112346969253974763250158651640355137042952203122145785306105832934520092285473066159678172087704585829616123231246212399849194110443296591202906245186624286589275251080091762023190936060504216096454976116171576916968266185800266901740838792896491992299431084712897928698556780752489610297273617552549662327369572535432786250345787077077532874719343518322197181938903596659619663864565278905008359997649872872606851985471252856944)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [111891202714177825100645824557356378747056210865493241280111401,101248867491562818833801255342198914298336918371124817520108338,29856964820279730287382827313308642,2053457107395612633542861158601404709956764148508570707023153858845848305497975689335040746487,16054300282750781633122409342364180067754599154939264780921041328397792739013659392084694751552507,1307903432148442744695979867255885919177775658247827783986812011668537074271412351304877581311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 420292218995369624909440253661418166282743668394822359914501085157742341796112773310535909947872703629678213716614219461851054603022329208047911768844766104522437204841118868688903132901028407109768634121772428035929185413763772823082416526093453140816577534698977318933378773637147264494842799468603247463198714957653522809137832218731128381651109962507026142607693844415439167982339610235407064335653135325461482334653675137199196263247868442075897870249318896184567835121864094470676904667620117898309698399364792855827584085323366285681102764479512353560995544220168213374929731713097105038996689865752784427973673884914626268495803030508981475492740629966558083535432870873709100566742624686237063920127335277466709676566332922617686424238217890996031481481649305426219880386018574064344456869529862475170095182917695728035082753537631064455943107346197721289158557683362967722272160521507539799436723827397144441915975493346800940036787565607925275107602743205295299369202728221695017402704138468020713517959549489194762085678846465800225761417103583435619706370883885916332912770337229173155760838076092412071220495601941469537307179253750860477496641504799558926154147411281173891339584780809259801906895357815371401053761006257565240941192708462110796210188160883410383386324060287698787202418071891990966638249964696172648293683282437736277640919043776170774113525740732524040252255629724429665573789701538941979563427846428806258208151734178298285263362148755087482975241225981499827681629874184199642177407578927935199623551929765732542759823660964234930027037856110515034812691852837182236610044934987292174008389371555105814861345635825833242478253285450882722091791721789419523861027674426265058752402165875915682336751972791533610304497842489275333582243946146281956709707474322856904708898711410540547172122133966745420337951288269891096298218689710193249853603445741591401082637243716150043709061308429301814238783689173621765563857478258940697756302326162020561486588578604379330373250199845968435781884300727769069784703487694601494013936870357804352519380282413348579200683793450754055899147178732306078906359134769254094610970314038941439796924115875254811512675267590027194039482880213413836890071351273678373398224908208167089319530780896460320448343916265775328714330426583691690547626971068099831220904195032721005738485984322717416244516828833716206356055062817886582336432467290923455776664668718690006944958336539823409506436594683257050150265823626307195159126879336111958686597847624993145177691849229932119761768913582415225767226481736914746441391033886541191034601336134467351719986933176440002779485778845523121391314608627011483126706592978901792997344696314141383792797780498986651304927082715582943873947352314734852476729845122284)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38483182627598191473486351598047496048301113355079181749609507878266567787263694925093938122553729936473687434241,4697654129345482357603314404073353619880968013054091907981500827256864446788273498763387795897630058717750274,4035080688742879955721924506508110824998260030114542173672827372906137678744151343188832103736027005548346934842137617412,4697654129345482357603314404014065355651802972106999200118354914534555460188893467696108728802851025393394694,4697654129345482357603314404073357238383756670957274177298258159576479588297037009227128646832177651550102537,568963797815901824353210435391300900437874290359458703772971470137409959676580768710732033313619329524746,4697654129345482357603314404051119728723013371398744924093975142447944278536178614147030146950205246665761803,4697654129345482357603314404058530422544629557682427205010011451524491237972254644604166999324264728996455438,38483182627598191473486351598047481220580979625887937553463336568412070196347644810718043704354370176617877185551,69453588600573953168116508226477160697981697074511491244329220316606977485980269538773361356039103505,68633302739554870952236975447250197520545842325061437614548307376776505076150146623808884563343680530,562244016042433502840725302863873618088311540326903311912195696033630601862395067989407344148976211436563,16855295421221851429684653975361427093713377391200754224327391634021398068421274456292480098018328,69453588600573953168116508225593454053240399469572149807023415351787458998796084355782223759499437082,1955679380531505415688832662780580134727778810148263648536664342724023870097328131110219129883,2221506864030021835537510339919148156199965,4660951431707867745096028784556704537316708369530274146731718901769698479486059273014391134375222522901799969,60127351070441838501715811740219018707928718475348298972086953560797515565812530990111759039755307900901076870184,1860309398155676692869920236953570023298632145753235848947887425182239502249337897,1955679380531505423832120558602204864558059940800997389875075174171913943095514945240747320362,492563259969059541006055929775874201255356585099502835537732150828953144163737520722608696592204712578417896328373335,60127351070441838501715812237542262528409623985647908176163038440753005974955552597966614398590235541822247117988,244588255926579839505246684027558601893,568963797815901824353210435391300568978801763151200471715165305269287464387417861900281549432628667589798,38182514128550852567826667803088523569698585445069903843478354722702855984833440639338379201709632036569622881447,4660951431707867745101500008149753434206321355598163420818670340440150574716877550629387971198476595161572520,232516524942011269675793794661150145914713825912237091807783518323640786592937,1860309398156108112900464135330440629058326959727525372945190378158614953016272042,1860309398156108052014987316827167243596934758014833930176974864950939088175867051,16821940995140300606395549648061053495636195470307889261768071951764579265801927115948928264152238,568963797815901824353210450213592948511505609428230865706343373783771337529161896289020626899396823458991,312791155741088584235636062642901185082969907119459602655699967670790186380979567731067978476020560469204744397759664,79967838809715181610926131388267903812624556133600005432978456842269194763801224984619919576398685360189452952753,9853439018091163115704439108794005329758883611969075633619983865786123848280452091649617593402833397887378610,9706655106667798538961346571494671765547903452662305641700778180065360784210789063933136406003785353947882675,9633263150956116250589800302845004983442413373008920645741175337204979252175957550074895812304261331978134708,9780047062379480827332892840144338547653393532315690637660381022925742316245620577791376999703309375917630645,9486479239532751673846707765545671419231433213702150653821969651484216188106294522358414624905213288038638774,4660951431707867745096028784556704537316721856087634746518353847986188472716946847063203506313690572990293175,16821940995140300606395549317006391687569896009638735595091627471080919620001973975619722010535096,252655443750771260376894798978278883658083568881616684622823617664845795244579440365249721,568963797815901824352542576239832096840420148448197600893353964336490876865599815416527737933110614009018,250666150805128495305484589045043597813545843386584236049886415645024133504810289440335035,257251089634792566357180706506193264954224002151997306574102846170820276059631477938665201923864946039332681848682301409267393724,1191613656427192413969727328244863507339724244678020555257627125166380901702139045013119914957833284723901,2562385147830997682058330625170646508199689479122613064955494135159113206833787456571750747517345407928337786918452438206,38182514128550852567826667803088523569698474963192005810099869884255579537648826968630001951513741578921471747263,43962784309699362827984426315038141711442090775692447427845478600373861198733486809085055899138130681828664364201850643260608,227088549579547086538286823461074237496104569542713003882683233064444126930113,4660951431707867745101500008149753434206321355598163420818670340440150574716877550629387971198476595161572546,312791155741088584235636062642901185082969906898468911595735287060081687772515133735417984827314233246359799677953219,79967838809715181610926131388267903812624556133600006437314734504138027769087597411813285398539532977059462751428,9780047062379480827332892840144338547653393532315690637660381022925742316245620577791376999829418962919204037,4660951431707867745096028784556704537316708369530274146731718901769709368521719593594930433540611276688958662,69453588600573953168034982451151379008840149187002690832789523925925443998468025081880751887668585672,69453588600573953168034982451151379008840149236072481521309084149728813694830579019965829615370478793,69453588600573953168034982451151379008840149187002690832789523925925362928253150802994478497461806282,568963797815901824352542576239832096840418502139926043302211780001181237884506980665280673238102973719755,2053459594133337476366644244144786609113410521075680832062423991099017717543906440924786435276,2053459594133337476366644203708157818369348773533252582643354224298591870739689101845172692173,568963797815901824352542576239832096840418502541905768622564017354578441869181741746166847996691673621710,568963797815901824352542576239832096840418502139926043302211780001180572621452169012830667575648025945295,124843250480307692486753229727242734612307309208930653868030076686642347546839083078755536,69453588600573953168034982451151379008840149187002690832789523925925200609552781261835664520653153489,568963797815901824352542576239832096840420148448197600893353741209251522223847736697976548326464225912018,69453588600573953168034982451151379008840149187002690832789523925925768596252264464969041840873514195,371894615992601448418451267613406859811512691084231945216688080360430392958509464775572643282214309678582106628924628,5376637732641374988141286099647038717660603233883367735864742795407526093437722827509582469768010808662005272928403432661,2562385147830997682058330625170646508199689477312257323797201994480203428433258008797323067283870277750986320133765571798,238730393131287282188659067643475733304759158070231608361628578733641155098333311051867351,1955681867269282137892053714317061622474531914899590426330349796028115621200570763770993943768,9780047062379480827332892840144338547653393532315690637660381022925742316245620577791378032865101489163576537,656327848222824095232090588335820155964429105698653288068823788255707811667881100000964919926644774693369651625305306,8478221264718500142582395318744064820415057273804039408299502432363916090033298493865426359002332,16821940995140300584163468514725506812191328684838938676561012132931161988604672493901563862033629,656327848222824095232090588335820155964429105698653288068823788279660727645126434729942969970071724833877910087640286,238730393131287282961654658484018877497451814645258459036152783616724449276536024117388512,1955679380531505418403482749871019008210020123804204432146700191439776684398886805627283285217,656327848222824095232090588335820155964429105698653288068823910921208171950995178509987004771685243780106514017133794,4660951431707867745101500372400168011217800010107219513210917233291773415584215252753004433289954568565794020,91052789640357589852147987599089733397646092618203771705631000994245197095037174456474527886118855910,13384328711061180567543245420100864007783429056083029009404972824460971797762030847810659915244930,410065309495358600155346587709922569682680735258244246394146954503124966573268868408603825684080597519161966695916935,109644487562831275577833791161729813774187926976915662739719352755678729659632591595393073736979686876,562244016042433502840725302863873618088311540326903311912195695941062498972878714947198272970462924482013,898207642114713809533614417161609238221939128324109275398766574893184202580821893658123709253435231675887,2562385147830997682058330625170646508199689477312367819148491543998490949225864696041674819097023799367663200285417907702,7358117004203735527699369305528714203093606974955689977184921369574708070850169504681520467909004849852818943]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 779359513352654361280593623492880768329746500813408437557192120081886026826404848453875186373092856614234838271334068616136790434553798297607287564151637917984913678232246309046389945941679161128078194831850274399905662006384047210713887809604706259880462205574695313664491683165483604498662855155768211812021342165322520355810312223570637592147821602212744256066769008323803025145962143449277652847861587161769521032491997060828487099868598435899510276593471392169959284515748236477350489237414820575490484253442115804237933634791352252584747420692795231670597189373965487704693286777322170919403461332065092944012202606212185398066328046791252491391015124420573184502895597629251756910954108891121507142353933684725626959002527794678481899656469945771366047324435920659702605317919127250186933209169336273140697670232032602278634140509517791007905088805988076415674970634844577347996078806094892972021810306480068037316981425855778852325332986198493672359612440331022492011408095492362985816131196315956635791063509815231678532882112943763688137959489756445960008217338216040129592335492865669814321471739998883928090634311230872643260084895621921863903002006742885129409618347358763866598072147840758199798578881514681518716460662664719399441523780895612820190149442622336544023117770294292331865506868447476665480096835238870916703803381568051402148166376954736692663503967236794912593640491005927795958306349244786420801558159631459287694426500579317335724713862353714526264672752047543502204542832375747783388218757808880295319010347350977921331829853263739188488169091997303796180117176159947678334709416805970487809921644433613156887675950696115776218002098148813030938824365201318659725444980015095097131268197878999788368029463731426154091360043373753089349657970681048367838427601612632641963674015060853868889636481516230965267456877418250110204922900318858574970387787292113890400763972522409800864067794116034463733164504652668185534404013090471031302332711943867043703978232857532146514419026981029649482314821885209707839983212571252335744941334573389177096393892794584361582186821180822141502988690107166976454164956877256634035707105197561828494391127646890221205173712472791777071914545255807554001473285078964263725700714500058480950791096624927995994849450803565437891745589792787530469048328219835612022213057348857385441798010644904423622629211693028106355501020121914585071971803545333352101819200678353583356066461865956271881040960017039795063228611093225287095721289843545966887524110804752594966112145280698681068853132897817225242810766879528697430618185835591981107344901210679860922492167708199893623768923561594893774901955971293253414590584278224689536414860746893745114560361530775421726530369355648969142161039617224873666076082795287382269380119376193924256659567315570269559862777864233850662736956536157735973871524320073981616163284108333971953294902322111010652796978410205265397348016330745704108763904899659530842301755477981279695261593847064938308697275323174479454763294357494075945418716755529525064377381892881475917194642889778692848307553424477702738697092342863467848573842192972355298099977819583352045382583756832553703709387645811169907181533681728088012496455269698894353627261833793148570514589329822384333655250334844862530)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [100895317769329749580889701965967186135791959756092619606409976398385430345098717469743890261518427669,312791155741088584235636062642901185082969906898468911595735336108925770386961926853160128656410335867861600699524634,69453588600573953168116508226477120228442212386099596506614485140737153174684184092563148822638863899,16821920623784858693980405617743024819819033009946192028338016641097985370099905890151188813424160,26936109636613862862281541545403972,38182514128550852567826667803088523581459050792059475888246579757025772293053942618070153794519973826782153516668,4660951431707867745108959735212383750330939034681600336671894905579552772830206793776530839661487542600050302,38182514128550852567826667803088523581459050792059475888246579757025772293053942618070147748562638122735154341503,38182514128550852567826667803088523581459050792059475888246579757025772293053942618070153794519973831181273769601,4660951431707867745096028784556704538752325536140072740264475067996321002676483763657002067680848452994049666,4660951431707867745108462411990807111797389976164230692508913046201525394840403835844621495283225231844550275,38182514128550852567928533528595157299112906477597329723701596051587219530459422080633236167848709586082053858948,568963797815901824352542576239832097015664738298348723176815804198768321985126960199053020417992834524806,24957425206979715608116861208895725531757870916587466278540745106070493694708649904978347678398413093324692568637732410205831,4660951431707867745096028784556704538752325536140072740264475067951708603969875108461820384074817270051874440,69453588600573953168034982451151379030232511999310146872169897971486185277183378713766672137304778377,69453588600573953168034982451151379030232511999310146872169897972817847181932610447131469089911973514,69453588600573953168034982451151379030232511999310146872169897972817847181932610447221560876353037963,69453588600573953168034982451151379030232511999310146872169897972817847181932610447131484485759116941,38182514128550852567826667803088523581459050792059475888246579757025772293053942618070153794519973826781885081230,38182514128550852567826667803088523581459050792059475888246579757025772293053942618070147749595727852856047412879,4660951431707867745096028784556704538752325536140072740264475067951708603969875108461819646042902742972868240,38182514128550852567928524079028691859844218684752188378483275881622020022388079930368406143267068335046449538705,4660951431707867745108959735234627592150733594919486056389569528454932021576445295920039940156744204711732882,4660951431707867745108462411990807111245223295310281980304689572964522878554837441064681105229103283541485203,94535326080625659639651436392640612177121666363729666338034827406849591610740230037010390432722960668959459088027328688602893560439686407834,4660951431707867745108959735212383750330939024807568558375305892920472465010875995119570827080301479637132955,568963797815901824353210479856367793264459865787463595429508460073187743037757676769002554727322932586201,8478221264718500142604107329570178360330810338065214069427079418285913264066288457426587223172863,568963797815901824353696228597054717076315620956939556757932738193076166314433274314845322205170839430914,568963797815901824352542576239832096840418502541905768622564017354578442355959572233806938171425704486661,4660951431707867745096028784556704538752325536140072740264475067996310093702160057950642343390326679631144712,2562385147830997682058330625170646508199689477312257323792263471596198167890845417387946342656117555190065322457345140489,4660951431707867745096028784556704538752325536140072740264475067862347731492725003648336103564500259259393802,38182514128550852567932598150859847682711052612543361632388384950806078335866408507092386522556122197163291813643,80118145535012706937511058146462421382378035433896747502307374095974710574803225383491653293834165345508210616099,4683695554794051466564952985584434107987896100,3046556999972293042618815503369342962030858179368539871593951908058050304171526142474473112493404763672319228668140431146,72151925796941502243122447249411826388642553247159236669818945270087904906406590124920655694395495702313188828971,1677031148742571843706129690780564124739417,8478221264718500142598679575387179163670330448142931823746457387673532206610760786269431325108060,568963797815901824353696184132893333613071782126927105217342059687616466900437533101272936930799907874725,4660951431707867745105479140416661284332586872653822338961289896375923913004929430378700758381162246063630276,54458067521958810265542,308709834677324086359133159065358227656590124267163046402752142732455116235262668562854925728211880573258369193816833862369290188,51971345130623693421481308292343247708283621678316950603605421406167951457221165887452940355734437718925961427949261336276188322731126231168426484803583]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 39187091625210344145590813137350391527382017817072957341196308316178732397403229968727949613714813429066788601810466450923927384269657307953339961467332424759097572384241157465894233036364880194753503371337404879998230230904627652267254023403826103233295050443781455316304346994289309735507728076931960449567436271159985340926762660645636742021308644319882212219357078302246269086648171827200129794043367114407460177867397080946855498658849038031963943911849747801324128168802310047826585242024021392274857283560303467812019143149678151843190872082244818815728685902948635898601336217755531526517336917108593861659076631096159818631788921497320407728419896576416075478738118830701436294035397633244216297845584059920124934872281735425407009623512123481147731965243152794704450465837906499488579920703254291767295034119670998963766223129640825337902402200335923504856275609712409454426397300658019317315178798595848414039798377780888223279163380794108954497586084877206153705684051039596347385243563752865565904044912865842783355046192086634479775919478332011791720667144845355368623146370372732309207694815202226016808576625177368100022818919646726528226379821489925911968912051142545116872903172958566909162502896212931812286785006314803269185094281456813363074099853762960851753869459368883473634597213194615396158956144859893902716854960137220703639217492079185432669805585377950526443679919957846146672968053899538568653130898005420291968479761617783707939967057706996293134188535991465997729367206321295759305938541451033213860355101337893605203712977301098938843685011568520536151403018879896374182126629297981565129342157141649665460579575452313274495424544283284143642386600837033030328206716395048217284514123252553882198353796248997701049642655747404264151364088765259014935793569517154551187658253430118282264490686527441343457702645675817239900419256103146406279882786676357189298872564495576129721762379073364340454671825822043110276756153882300653320817116488377086898462484208721463445125296713332583490665773684655239360614136533903281910730868339596931207036756185484994982944332496795353658706955504372755345081347661551595019959163683084498395807785509017927916182261721254653230052637809893439990257937341871195118123184464006971362466155759167028378497554424326490763816534968688038080569976284326495632385400100431708911219284585924858412160026716965354865985126479128987898600257660257312011829131007556126053562960538192350711047691538368700596285070445985360976732733752225328021118165290083343811397748843594363819997843422440310991708303826775415657588597850881728386773710976505430365320473270855001732509823177087727031052903034250153216065012047147943117767179169105108825867224665170509592795547030888954877495658798814684503631812147838058510260689951684725084484411415291683829468759671574714637547120800734943904884829013362354594647032222577271873980252521247196304188333405826934915094280522342198723867210847719360938442560868560145109779509753398981158009794265842206530101041865011543047873512474516188151937351811773)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4660951431707867745096028906106909123256664822723459098887933204973245382368951564743158584717453578983286803,69453588600573953168116508225593454053237587229903005317412713966691368962903296948501319316477683732,69453588600573953168116508226477147218008363499191593910821676806791640667408058268487120804233979926,200727545178490135020066913912680294518,38182514128550852567826667803088523581459050792059475888246579757025772293053942618070150167742641096878335305886,568963797815901824353210435385872814795802566490377290818011561241638281008895377967473668332747271284896,69453588600573953168034982451151379031879221858256238047838575111780306443842400234785600769253025962,568963797815901824354181769830174440139605083408146807675647691577885897065552974476424200763980860467380,408833996801721272679962973637140853075385005983651120849921560232115871075598595119121715062600194081904696850753722,8478221264718500142582396091982298476390849580463897493839776817644241322434056637473559519799707,127612784377265606131981813046359271837,15577732467927930598208705726163361,4660951431707867745096028784556704538752325536140072740264475067996310094366936354744891820620113992258529699,4660951431707867745096028784556704538752325536140072740264475067951708615268394222083897570521066679933446575,69453588600573953168034982451151379030232511999310146872169897972817847181932610447131469089643538866,100895317769329749580889701965967186135791959756092619606409976398386160591075029886330750946727012789,68633302739554870952236975447250197520545842325061439442406701164680399682199940753479207434991020470,26936159182021465998391956910680503,69453588600573953168116513654341771638727006575000369620371333345876726431436435073230212114547845560,29856974723800044120091452048320953,379282492154425413270753587635167726818423862050363023398448710621707579683228157318606306517721954625371188641245626,75909557226681998360512834863223014610254922384279337159384754592863995354113446975936247055128775697818062006716,379282492154425413270753587635167726818423862050363023398850567759359110315146101756161001468677174568982759526738366,5366550819055098001462942665409929408135020846642144461406918774459699853361021338999640612628336552964141683177112578495,2562385147830997682058330658618778235594134685850250545253084461675075537896600077454984299161090328124314693100634220992,37731557207405488171185931035143009342453233681061865421563524051757931111873352780147000174300813457697814981057,151847786070517166537954557743928679203868209431192774606315859250032568705755402322047562922128026910265163524144880104986277265111907412419,826535263452210327648864236519446083313172317908335156090869677237352842551670132238726936990672994019784,69453588600573953168034982451151379018714783665175524963029936160798417113329882758968516164255328713,69453588600573953168034982451151379018714381930664460215461050670275331822679252208220070466046503370,8478221264718500142614058212239010220875023469589398186508219807511937594022251246645482287638987,69453588600573953168235079324972465837354136158221045858843712350816068364948644960834359993351383500,561516770812749880994642775885586648229149071012854181310838993548716444901910797800673776663132881176150326118558157,561516770812749880994642775885586648214327683590477708296621907467604392696692239763471784466082310423137445524646350,69453588600573953168235079324972465837351323918551901735054462431654004695117037198631437824289778128,69453588600573953168338858890571201760785749994018830698520640847280549698802264020217409922834475473,568963797815901824352542576239832097029164459293746143144532481953266826229276248567013124279810197137874,8478221264718500142614058212239010220875023469589398186508219807511937594022251246645482287638995,69453588600573953168294394728304072341743098735775494541904985173168862543055096129861464496082627028,568963797815901824353574685801353899804926296516691245956900389748856529960111955739724457376220746721749,568963797815901824355031813460459905812572752624818770265239668436886604576456497868743812684042255575510,8478221264718500142614058212239010220875023469589398186508219807511937594022251246645482287638999,75759287204082110081238106262747475838144027880143540151104117585991013193167352096765554586650816707491023399385,561516770812749880994642775885585919609735243366436367806965095994486781274465090685209099065141770636502488909457883,84326733843343416081889013344334259279443098394014007918850752879377814353842063245692367475842066795221047421404,591068576128544786375659087867181681857285570090636807307591000389133170633377001825652355017899529236339221323688413,75759250501384473100697874334213032400472921207425308375525200844014766971292418840128872195417450440289266280926,4660951431708034627252741521014585514002108783795992461639287987557570920714973024626300869070337710154164704,18535796155670416062336337231333061932989859471845433992161633976473418407545227889950778558613411326930718755395532332929314195354266081,561516770812749880994642775885087746388972581083605609256309069073002731756937387396595481142131201202430913196173796,377072607212223977446512224336745679370360264558400929191840809041616486420260166897612097542435063266776210518597007939809159654,8807603649199690506409906662563455555867249709276294727107100403805622610916748404421052766149443413459708391,72151925796941502243122447248986615596738927707712273163081347986673085508337737566833192809899070655324196284904,8807603649199690506409907087522275730245483972908586844751861231832118653572268678255017396534755802099067369,72151889094243864628509955380387687053370638743836499376870826098169977312634162664676491316615609760599148440042,620619780107341599813061336034309188497746377224948899970028110676155854643167129843292848089786744420664699061905899,11539956796951374467730888231395074065865247898194624165789100733929434496658469514276909204552571393021425829036034955826050011274258924,4115773534356751653348357951356681355028340527214545905294171698678280077216849287902754940800055558424680817939399682541,568963797815901824353149726981179521570656081402777184594412377606863157341832781010099963438049861413359,592299588153683067879235775963822267910600914030812113485464140397362455901134465401999035036980509369946891903674865,38182514128550852567826668798827799537718598349078565266621565698844534679088065726613238393447800180506510862834,253903155390880393044806501478205204983,11539956796951787647893829700595935422179882072975168699379958735515902966084986547485749839535964986715527806109656762624805722535340540,7538312143804615467270887187165818113058539342203088429933929745766789219262667521446702495795090786652115599097503676205070538202184537895316905166905188395519]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 223106752567140222737724936556757827458868179674225407760313968291284557572485826658469520198992938421801003876261277127810409213513126246170322142063081597903778057439758600298837474541673410045580185987193340083954164996670858214152571850967903636806002363172516199741599931798236732235079017835556530936895973303735725639558071979592227726060144697593533269303923329804698356622323662536336784685530546601971845085154484765693757673755662365853463544596962988932807583072626084488315105384960267129808942594688264761035596366635951644132285562905914078913076194056031163114562346530436447746950898271255303969322207566870640167496446910847221498084511925078149143641897977820794663101928067846054461288529327637834741960072070695956685039984005699807741884644155064177018142633756955449579084250720306864274472656519611351512362402314386072369721064491909411124454735624165200295751161071896787898839701368259887085464267002440681686413904264832156861344036480203094206121460850005496506432048659220210980848679408644811777612670767754223920548449777370752546319614998796196158432866874082694985891653398779303380264794217621800667067942855250634324962056730801881612863090705710002261724017918975402090633487366462839640047850639668489086922403675216403011740950523250767464020712023612105889970849995028060486762999604565431045453428591758098647962225846381337196104218678650749396536261342268279324303601081253706811787132235634276744814732973761753802160472656625119838466536823817656024504180735059418152781695192829107969669074158597432225376447145970658897859533911942252392937835660386217081878132922535002155166436602072059171043879305953399275327325662805953827923972874299793697081156754433198001471712883308497841956642408608541404560050239134687176239373587004380665214399662113860489228700477150889613616425493898610603607598192523511600269100570848370279996314561518724439510006165367542059987369018828982577957525609475980806781869843191821560789463857203721903836720930287753840394988114633214936371466356906114248837124120413888763825770109049459005520516589627867198965970035131344755245473111139478051330619272805283178388927142135471552355122303705244250235413515637750972396455886690456165681450073560843621387885628874353823111877348187480692833823475935828752099641088878073813083826237299449275238620076173346855348081484906251179872981260413578105158079729728639321506382532510734212610725892929508842855107048488789061855650009569675321696601004281460076102240207367094788078514077778709623757079266081131628809349259252983306190903329165544652756341047483454867611923561202725805891203128957421133833220321748276756070662654865005284667044581843295586555357627658709493454685747648368243518962009497147376189025846192299213930368965177357474298422702342749828065048016355664153908789306247611864017160024440318889051352076948466656248791213599661182075168194174949005922363621359760093243597969018374853700153394790932856714839639723218308521498571135949778497302606840371270328926052594110861118866457770586808376409096993294427929803050518105045978154881202429618103504210848)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2528899519904839966203486802522566282777666228376255307758165388946305634690717254815738996306211557152605060433702735224753310771805,826534443166349308566648438505203188824407734321910739817538384956803881514218507981548769801929442306807,1034939119228332536936327553557625100491613396355976952825857209474497076603265312930469620487,14117646537874138224974213727496970,5094300195367348492883453339556108222031256139277203125169452467328242019241874879884619275937350033117780181581987687216,568963797815901824353149726981179521570656081402777184594412377704864479015043251446923284294000720325570,568963797815901824352542576239832096840418502139926043302212627494843630320972823334526098882831346412506,568963797815901824352542576239832096840418502139926043302212627505735990511715400084306386249899495762924,312791155741099783507594830644334309957552962485045993451338487492786876386269020984597473186046804056006453117430780,2532121941139994698533725364550791434513423485462600129136769830490564420400293329758096092108374922097377405855225457663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 22731154757313715659483112647902185304292197700940592807227495850246381552696780667192364468787130338644699751824052484821343939300201699475676685067541797172712748461253376224994625880914985581880184069679326711638548513050764604138387241004153043927621079223579513115227662551075798642019682428751644349702356635470931897825868915643281313608494635934240936976949089418427047997550752159853197333920387426296788168570186811635427068938939884923706045528695654060731071350665267577258060948889337558129198744789374957623462163901906077930596487266970455936748343342403923642540172654737289270410754407130406664367798883104911181361984851154870352656046507371265375395290101226193124225736775495988115600476491567079698670862642907274919923393442097534271846276354385726454070464202250178263054507823772170145717086700153695462729946393516445072964370056566436957920654145935327280206029589984518497279638539728967583923232517183183392695172678656837201450967971771877395749809428058300197340215834971170546655072078439434793822425967467956712400662161870540765189867419805684020989313254280806415173599189406156951596621474907607870917261967253966241829158228869872223008277738715448756573837074926688737925714628921081497985027951068561985750662173291815843215575070375030811395358945442238159989718198565997608345190755716725191346807552608382517989996569224109473120655632078169737807480570406241875530632761169340822393625454375403226610528961948753655948101125503878315062906789095061594064870047726071053959749589362259561499444552954682998663655791205128859582514011048223186881542867086202924663452997641177094068469527098155905268702352747208912368814968598345817357751874008430813917863408572645655966922627403938889627969360407847232736101303107392650790801306526839813658061358631362078687832055290510960262921996728449883563132931725191865712835211050401802312823342780027850017576721795494088596213328429950300209216058849398613941887051715767141674269386665953866003868150205198877862498598679746121787581022584980853061712628560657448063265094466567215263127049438275472272274929129063271043028592660584079652131943451779225425543590364174301433526626793265357539454271407839632868784309917822625813934679422082536849034782001476291163063938680347158620515584743837998730917810598892402721705027708041201210812265623690747735366843617028026656671801312860069744378293349096964857431039848635982380340149403355464952177254165953862165528121996898423465967147172368218971201669021854682861554625381018009195710088374945758108672771710634269487470289585998161142023253088214911039190405595256923081177802943859144963043524066729818533354636344247362268116473850436715416197184254973585547965162351659721523968140060687647440966704254702643387553915164663745352253424353870049377514564165135090133296381707190653901099649937)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126335341702677311637735297065139782732949514296711078409843183024279823350185935136468255]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 288 s14 11264 (Replay.Compact.unpack 288 11264 409649097526935652706517368443462189809678852850753546163345355279893651500565773907763626002879000675484839837678207795160009825928589906450300960596051920503066840087655929615282065824804526891729370616554160084138734105850261998994907243347940371264483517494382845529553088375884582481787102581020235157705455742867577734129345258157504251447687585966936876437163267233773706756480955596697131125444844350231220902250466573154136547360364600554823215819228291076659604719089352291939860749533945389599389618941026708647006519246910089026781677710584662314420089839734806622851178641723298930957259928308395560651486564514066985901461541772001182705270825872465684788345199050082861859387185394860707998765812565296190216827756777149217044251143659422153101153073606069453454271097291396955744101034284692307177862350939272658517264427187122957155661821088574232640765696870503565989565341745685861832190671729344032129938465446338511034854523097546591604970937521514374396024239699932936619453934600259731427864309411587111989656317948515897531134172098872825045702430744058577739817695412282171976290776209128923787214278422102178898766527890245673992311683309239993722599585040917017869408626393142764940374875755552044139827458535297415945030993644171091062516374187411542675362990059273404928173380453753116643316077561876390613131224236346208432887337049414185365538588282193320151203644097193559471139776303268636327075749780883940031428102960091656455715215573525699178522018280208854821932007646994764401990173686972872340407184954693530624247641604127955474815236896931751426086363153578059979160270254578829980987771998787788409159583230210801002389548794770237138011199997)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151064761179411138527755585965714833584039260604501098125266165896052744 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11551
  rw [show get s15 11551 = 33471151064761179411138527755585965714833584039260604501098125266165896052744 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151064761179411138527755585965714833584039260604501098125266165896052744)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b54 : f 54 = false)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151064761179411138527755585965714833584039260604501098125266165896052744 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151064761179411138527755585965714833584039260604501098125266165896052744 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=77 ∨ z.val=99 ∨ z.val=108 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b38,b49,b54,b56,b61,b63,b65,b76,b77,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b23 : total t p u 23 = true := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b54 : total t p u 54 = false := by
    have eq : total t p u 54 = true ↔ (∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 53 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 53 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b38 b49 b54 b56 b61 b63 b65 b76 b77 b86 b91 b112 b113 b124 b125 b127
